-- Prove2me | Theorems.hex_8e.hex_f5.Thm_SimpleOmega94_halving_reset_prep
-- name    : SimpleOmega94.halving_reset_prep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T23:08:26.762907+00:00
-- url     : https://prove2.me/theorems/8ef56f07-eff1-5b6a-9191-6b21e428d5d4
-- title:
--   Halving Pass Reset Preparation: Base Partition, Contact Dealing, and BvN Packing
-- statement:
--   This theorem establishes the complete pure-combinatorial preparation for the degree-reset and base-partition step (Steps 2–3) of Proposition 7.4 (`SimpleOmega94.halving_pass`).
--
--   Using the explicit dual-Fourier mixing family `mixThetaIdx` over $\mathbb{F}_2^{\mu}$ (built via explicit bitwise polynomial arithmetic over $\mathbb{F}_2[X] / (P)$ from `halving_mixing`) and the explicit Birkhoff–von Neumann decomposition `bvnDecomp` and base-marking scheme (`baseExp`, `baseMark`) from `halving_colonies_and_bases`, for any routing exponent $a \ge 2$, active degree bound $\Delta \ge 1$, and open masked network $(H, E, \mu, \mathrm{isFrozen}, \mathrm{src}, \mathrm{dst}, \mathrm{shift}, \mathrm{width}, \mathrm{loadNat})$ on $2^\mu$ blocks with dyadic group size $r = 2^\varrho \ge c_{\mathrm{res}}$ ($\varrho \le \mu$, $\mu_{\mathrm{out}} = \mu - \varrho$) and error floor $\sigma \ge c_{\mathrm{res}} H 2^\mu B / r$:
--
--   1. **Explicit base partition and unmarked-depth smoothness:** Defines the pure natural-number base partition (`eV`, `sV`, `jV`, `baseMarkNat`, `jUnm`, `contactOverNat`, `isBadNat`, `badLoadNat`) across the $\mathrm{numH} = \mathrm{explMixNumH}(\mu, \varrho)$ dual-Fourier automorphisms, proving unmarked-depth Lipschitz smoothness $|j_{\mathrm{unm}}(u) - j_{\mathrm{unm}}(v)| \le \mathrm{stepOf}(e)$ across active and tether edges, frozen/active load bounds, and full-degree logarithmic growth
--      $$
--      \lfloor \log_2(2 D_{\mathrm{full,out}}) \rfloor \;\le\; 270 \lfloor \log_2(2 D_{\mathrm{full}}) \rfloor.
--      $$
--
--   2. **Contact terminal dedication, good-base dealing, and Birkhoff–von Neumann permutation packing:** Constructs the dedicated contact terminal intervals (`qOfEdge`, `contactOff`, `C_out`), good-base input-terminal dealing (`termOf`), symmetric contact unit ranking (`unitOutTerm`), and Birkhoff–von Neumann permutation packing (`L_slices`, `matM`, `bvnPerm`) on $Y = 2^y$ ports per block, verifying contact symmetry, exact permutation routing of active units across slices, and per-cell capacity bounds.
--
--   3. **Expected bad-base load bound:** Averaging uniformly over the dual-Fourier family $\Theta \in \mathrm{Fin}(\mathrm{numH})$ bounds the expected bad-base active load by the allowable error budget in terms of $X, Z_q, \sigma$, providing all combinatorial, structural, and probabilistic estimates required to construct the complete degree-$\le 3$ reset step in `SimpleOmega94.halving_reset`.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step 2 & Step 3 Combinatorial Preparation for Proposition 7.4 (`halving_reset_prep`):**
Pure-`ℕ`/`Bool` explicit Step 2 base partition (`eV`, `sV`, `jV`, `baseMarkNat`, `jUnm`,
`contactOverNat`, `isBadNat`, `badLoadNat`), contact terminal dedication (`qOfEdge`,
`contactOff`, `C_out`), good-base input-terminal dealing (`termOf`), symmetric contact
unit ranking (`unitOutTerm`), and Birkhoff–von Neumann permutation packing (`L_slices`,
`matM`, `bvnPerm`) using the explicit dual-Fourier family `mixThetaIdx` from `halving_mixing`
and `bvnDecomp`/`baseExp`/`baseMark` from `halving_colonies_and_bases`.

Proves all deterministic base-partition, unmarked-depth smoothness (`|jUnm₁ - jUnm₂| ≤ stepOf e`),
frozen/active load, full-degree (`Nat.log 2 (2 * D_full_out) ≤ 270 * Nat.log 2 (2 * D_full)`),
BvN-routing, contact-symmetry, and expected bad-base load bounds needed by `halving_reset`. -/
theorem halving_reset_prep :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      Option.elim ((List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)))
        0 (fun c => 2 ^ d + c)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bvnPad (Y L : ℕ) (M : Fin Y → Fin Y → ℕ) : Fin Y → Fin Y → ℕ :=
      Fin.foldl Y (fun R a =>
        Fin.foldl Y (fun R' j =>
          let rSum := ∑ j' : Fin Y, R' a j'
          let cSum := ∑ a' : Fin Y, R' a' j
          let add := min (L - rSum) (L - cSum)
          fun a' j' => if a' = a ∧ j' = j then R' a' j' + add else R' a' j') R) M
    let bvnDecodePerm (Y : ℕ) (hY : 0 < Y) (code : ℕ) (a : Fin Y) : Fin Y :=
      ⟨(code / Y ^ a.1) % Y, Nat.mod_lt _ hY⟩
    let bvnIsValidPerm (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) (code : ℕ) : Bool :=
      (List.finRange Y).all fun a =>
        decide (0 < R a (bvnDecodePerm Y hY code a)) &&
        (List.finRange Y).all fun a' =>
          decide (a = a' ∨ bvnDecodePerm Y hY code a ≠ bvnDecodePerm Y hY code a')
    let bvnFirstCode (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) : ℕ :=
      ((List.range (Y ^ Y)).find? (bvnIsValidPerm Y hY R)).getD 0
    let bvnStep (Y : ℕ) (hY : 0 < Y) (R : Fin Y → Fin Y → ℕ) :
        (Fin Y → Fin Y) × (Fin Y → Fin Y → ℕ) :=
      let f := bvnDecodePerm Y hY (bvnFirstCode Y hY R)
      (f, fun a j => if f a = j then R a j - 1 else R a j)
    let bvnDecomp (Y : ℕ) (hY : 0 < Y) (L : ℕ) (M : Fin Y → Fin Y → ℕ) (l : Fin L) :
        Fin Y → Fin Y :=
      (bvnStep Y hY (Nat.iterate (fun R => (bvnStep Y hY R).2) l.1 (bvnPad Y L M))).1
    ∀ (a Δ : ℕ), 2 ≤ a → 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * 2 ^ (s_c / 2)
      let y : ℕ := Nat.clog 2 (16 * K_1 + 2)
      let Y : ℕ := 2 ^ y
      let w₀ : ℕ := y ^ a
      let h_row : ℕ := max 1 (Nat.clog 2 w₀)
      let h_rc : ℕ := max 1 (Nat.clog 2 (K_rc s_c))
      let h_bad : ℕ := max 1 (Nat.clog 2 (Δ * K_rc s_c))
      let W_det : ℕ := 2 * h_bad + y + h_rc + 4
      let m_f : ℕ := Nat.clog 2 (2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1)
      let fExp : ℕ := 8 * m_f
      let F : ℕ := 2 ^ fExp
      let c_res : ℕ := F
      ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (hϱμ : ϱ ≤ μ), Δ ≤ D_full → 1 ≤ u → u ≤ B →
        1 ≤ S_scale → c_res ≤ 2 ^ ϱ →
        ((c_res * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let μ_out : ℕ := μ - ϱ
          let numH : ℕ := explMixNumH μ ϱ
          let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let M_real : ℝ :=
            (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let θVal (idx : Fin numH) (x : ℕ) : ℕ := mixThetaIdx μ ϱ idx.1 x
          let baseExpInitNat (v : Fin H) : ℕ :=
            let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
            ((List.range (ϱ + 1)).reverse.find? fun e =>
              decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
          let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
            let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
              (fun e => eCur (dst e) + stepOf e / 2)
            (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
              (fun e => eCur (src e) + stepOf e / 2)
          let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
          let sV (v : Fin H) : ℕ := 2 ^ eV v
          let jV (v : Fin H) : ℕ := ϱ - eV v
          let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
              loadNat v (natToBits x.1)
          let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
            Nat.rec
              (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
              (fun rem prev r' v p =>
                if r' ≤ rem then prev r' v p
                else
                  let j := ϱ - (rem + 1)
                  decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
                  prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                  (List.finRange E).any fun e =>
                    let s := stepOf e
                    if 1 ≤ s ∧ s ≤ rem + 1 then
                      let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                      (List.range (2 ^ s)).any fun q =>
                        let p' := ((p <<< s) ^^^ q) ^^^ τs
                        (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                        (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                    else false)
          let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
            baseMarkTableNat idx ϱ (ϱ - j) v p
          let jUnm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ((List.range (ϱ + 1)).find? fun j =>
              decide (jV v ≤ j) && !baseMarkNat idx v j (θVal idx (bitsToNat x) >>> (ϱ - j))).getD ϱ
          let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
          let sumWEdge (e : Fin E) : ℕ :=
            ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
          let numCap (e : Fin E) : ℕ :=
            sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
          let denCap (e : Fin E) : ℕ :=
            2 ^ (μ - eMinEdge e) * K_1
          let qOfEdge (e : Fin E) : ℕ :=
            (numCap e * Y + denCap e * (8 * F * B) - 1) / (denCap e * (8 * F * B))
          let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
              if isActEdge e then width e (natToBits x.1) else 0
          let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
            decide (contactLoadNat idx e c * denCap e > numCap e)
          let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
            baseMarkNat idx v (jV v) p ||
            (!isFrozen v &&
              (List.finRange Δ).any fun aIdx =>
                Option.elim (actInc v aIdx) false fun pr =>
                  let e := pr.1; let isDst := pr.2
                  let d := eV v - eMinEdge e
                  let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
                  (List.range (2 ^ d)).any fun subC =>
                    let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
                    contactOverNat idx e c)
          let badLoadNat (idx : Fin numH) : ℕ :=
            ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
              if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
          let C_out : ℕ := (8 * F * B) / (Y * u) + 1
          let L_slices : ℕ := (10 * F * B) / (Y * u * w₀) + 1
          let contactOff (v : Fin H) (aIdx : Fin Δ) (subC : ℕ) : ℕ :=
            (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
              Option.elim (actInc v a') 0 fun pr =>
                2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) +
            Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
          let isZeroAct (v : Fin H) (x : Fin μ → Bool) : Bool :=
            !isFrozen v && decide (outWidth v x + inWidth v x = 0)
          let binStep : ℕ := (2 * F / Y) * S_scale * B
          let termPref (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            let bx := θVal idx (bitsToNat x)
            let p := bx >>> eV v
            let off := bx % 2 ^ eV v
            ∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x'.1) = false ∧
                θVal idx x'.1 >>> eV v = p ∧
                θVal idx x'.1 % 2 ^ eV v < off),
              loadNat v (natToBits x'.1)
          let termOf (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) : Fin Y :=
            ⟨min (Y - 1) (termPref idx v x / binStep),
              Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
          let edgeWidthAt (e : Fin E) (isDst : Bool) (x : Fin μ → Bool) : ℕ :=
            if isDst then width e (xorVec x (shift e)) else width e x
          let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
            let eMin := eMinEdge e
            let bSrc := θVal idx (bitsToNat xSrc)
            let c := bSrc >>> eMin
            let off := bSrc % 2 ^ eMin
            (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
                θVal idx x'.1 >>> eMin = c ∧
                θVal idx x'.1 % 2 ^ eMin < off),
              (width e (natToBits x'.1) / u)) + chunk
          let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool)
              (aIdx : Fin Δ) (chunk : ℕ) : Fin Y :=
            Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos y⟩ fun pr =>
              let e := pr.1; let isDst := pr.2
              let xSrc := if isDst then xorVec x (shift e) else x
              let d := eV v - eMinEdge e
              let subC := (θVal idx (bitsToNat x) >>> eMinEdge e) % 2 ^ d
              let rk := unitRank idx e xSrc chunk
              let t := rk / C_out
              ⟨min (Y - 1) (contactOff v aIdx subC + t),
                Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos y) Nat.zero_lt_one)⟩
          let unitsAToJ (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x.1) = false ∧
                θVal idx x.1 >>> eV v = p ∧
                termOf idx v (natToBits x.1) = a),
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 fun pr =>
                  (Finset.univ.filter fun ch : Fin (edgeWidthAt pr.1 pr.2 (natToBits x.1) / u) =>
                    unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j).card
          let matM (idx : Fin numH) (v : Fin H) (p : ℕ) (a j : Fin Y) : ℕ :=
            (unitsAToJ idx v p a j + w₀ - 1) / w₀
          let bvnPerm (idx : Fin numH) (v : Fin H) (p : ℕ) (l : Fin L_slices) : Fin Y → Fin Y :=
            bvnDecomp Y (Nat.two_pow_pos y) L_slices (matM idx v p) l
          -- Input masked-network hypotheses (identical to `halving_subround`):
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          -- (1) Parameter, mixing, and full-degree bounds
          (1 ≤ numH ∧ numH ≤ 16 * μ ^ 2 * r ^ 2 ∧
           1 ≤ y ∧ 16 * K_1 + 2 ≤ Y ∧ 1 ≤ w₀ ∧ Y ∣ 2 * F ∧ 2 * Y ^ 2 * w₀ ≤ F ∧
           1 ≤ fExp ∧ fExp ≤ ϱ ∧
           L_slices * Y * w₀ * u ≤ 11 * F * B ∧
           C_out * u * Y ≤ 9 * F * B ∧
           Nat.log 2 (2 * (D_full * K_rc s_teth * (Y + 1) + 3)) ≤ 270 * Nat.log 2 (2 * D_full) ∧
           (∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ) ∧
           (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
             θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1) ∧
           (∀ idx : Fin numH,
             Function.Bijective fun x : Fin (2 ^ μ) =>
               (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ)))) ∧
          -- (2) Base exponent bounds, smoothness, and total base count bound
          ((∀ v, fExp ≤ eV v ∧ eV v ≤ ϱ) ∧
           (∀ e, eV (src e) ≤ eV (dst e) + stepOf e / 2 ∧
                 eV (dst e) ≤ eV (src e) + stepOf e / 2) ∧
           (∑ v : Fin H, (2 ^ μ : ℝ) / (sV v : ℝ)) ≤
             (2 * σ + 4 * M_real) / ((F : ℝ) * (B : ℝ))) ∧
          -- (3) Unmarked depth `jUnm` bounds, load cap, coincidence on good bases, and universal smoothness
          ((∀ idx v x,
             jV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧
             baseMarkNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) = false ∧
             subLoadNat idx v (jUnm idx v x) (θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)) ≤
               2 * F * S_scale * B) ∧
           (∀ idx v x, isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
             jUnm idx v x = jV v) ∧
           (∀ idx e x,
             let j₁ := jUnm idx (src e) x
             let j₂ := jUnm idx (dst e) (xorVec x (shift e))
             let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
             let p₂ := (θVal idx (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
             let τ_lo := θVal idx (bitsToNat (shift e)) % r
             j₁ ≤ j₂ + stepOf e ∧ j₂ ≤ j₁ + stepOf e ∧
             relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo < K_rc (stepOf e) ∧
             applyRelCode ϱ (stepOf e) j₁ p₁ τ_lo (relCodeOf ϱ (stepOf e) j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
             relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo < K_rc (stepOf e) ∧
             applyRelCode ϱ (stepOf e) j₂ p₂ τ_lo (relCodeOf ϱ (stepOf e) j₂ j₁ p₁ τ_lo) = some (j₁, p₁))) ∧
          -- (4) Contact terminal counts and disjoint intervals inside `[0, Y / 2)`
          ((∀ e, 1 ≤ qOfEdge e) ∧
           (∀ v, isFrozen v = false →
             (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
               2 ^ (eV v - eMinEdge pr.1) * qOfEdge pr.1) < Y / 2) ∧
           (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
             isFrozen v = false →
             actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
             s₁ < 2 ^ (eV v - eMinEdge pr₁.1) → s₂ < 2 ^ (eV v - eMinEdge pr₂.1) →
             (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
             ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
               contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂)) ∧
          -- (5) Good-base input-terminal dealing bounds
          (∀ idx v (p : Fin (2 ^ (μ - eV v))) (a : Fin Y),
            isFrozen v = false → isBadNat idx v p.1 = false →
            (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
                isZeroAct v (natToBits x.1) = false ∧
                θVal idx x.1 >>> eV v = p.1 ∧
                termOf idx v (natToBits x.1) = a),
              loadNat v (natToBits x.1)) ≤ (3 * F / Y) * S_scale * B) ∧
          -- (6) Good-base output-terminal non-overflow and capacity bounds
          ((∀ idx v x aIdx pr ch,
             isFrozen v = false →
             isBadNat idx v (θVal idx (bitsToNat x) >>> eV v) = false →
             actInc v aIdx = some pr →
             ch < edgeWidthAt pr.1 pr.2 x / u →
             let xSrc := if pr.2 then xorVec x (shift pr.1) else x
             let d := eV v - eMinEdge pr.1
             let subC := (θVal idx (bitsToNat x) >>> eMinEdge pr.1) % 2 ^ d
             let rk := unitRank idx pr.1 xSrc ch
             rk / C_out < qOfEdge pr.1 ∧
             (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
             contactOff v aIdx subC + rk / C_out < Y / 2) ∧
           (∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin Y),
             isFrozen v = false → isBadNat idx v p.1 = false →
             (∑ a : Fin Y, unitsAToJ idx v p.1 a j) ≤ C_out) ∧
           (∀ idx e (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
             θVal idx (bitsToNat x₁) >>> eMinEdge e = θVal idx (bitsToNat x₂) >>> eMinEdge e →
             ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
             unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ →
             x₁ = x₂ ∧ ch₁ = ch₂)) ∧
          -- (7) Birkhoff–von Neumann matrix and permutation bounds on good active bases
          (∀ idx v (p : Fin (2 ^ (μ - eV v))),
            isFrozen v = false → isBadNat idx v p.1 = false →
            (∀ a : Fin Y, ∑ j : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
            (∀ j : Fin Y, ∑ a : Fin Y, matM idx v p.1 a j ≤ L_slices) ∧
            (∀ l : Fin L_slices, Function.Bijective (bvnPerm idx v p.1 l)) ∧
            (∀ a j : Fin Y,
              unitsAToJ idx v p.1 a j ≤
                (Finset.univ.filter fun l : Fin L_slices => bvnPerm idx v p.1 l a = j).card * w₀)) ∧
          -- (8) Expected bad-base detour load bound
          ((W_det : ℝ) *
            ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
            M_real + σ) := by
  sorry

end SimpleOmega94
