-- Prove2me | Theorems.hex_77.hex_89.Thm_SimpleOmega94_halving_mixing
-- name    : SimpleOmega94.halving_mixing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T14:58:38.82911+00:00
-- url     : https://prove2.me/theorems/778921a9-cca8-5d35-b505-83ab404f59cd
-- title:
--   Explicit computable mixing families for Proposition 7.4 (Halving pass)
-- statement:
--   **Explicit Computable Mixing Families for Proposition 7.4 (Halving Pass):**
--
--   We construct explicit bitmask implementations over $\mathbb{F}_2[x]$ (`polyMulBits`, `polyRemBits`, `polyMulModBits`), the lexicographically first irreducible polynomial `irredPoly d` of degree $d \ge 1$ over $\mathbb{F}_2$, the $\mathbb{F}_r^\times$-multiplication family on $\mathbb{F}_2^\varrho$ ($r = 2^\varrho$), the affine thick/thin coloring family on $\mathbb{F}_2^\varrho$, and the explicit dual-Fourier mixing family $\mathcal{H} \subset \mathrm{GL}_\mu(\mathbb{F}_2)$ of size $|\mathcal{H}| \le 16\mu^2 r^2$ (`mixThetaIdx`), proving:
--
--   1. **Irreducible polynomials:** For every $d \ge 1$, `irredPoly d` is a minimal degree-$d$ irreducible polynomial over $\mathbb{F}_2$.
--   2. **$\mathbb{F}_r^\times$ permutations and dyadic collisions:** Multiplication by $\alpha \in \mathbb{F}_r^\times$ is an XOR-linear bijection on $\mathbb{F}_2^\varrho$ such that for any distinct $i_1 \neq i_2 \in \mathbb{F}_2^\varrho$ and depth $j \le \varrho$,
--      \[
--        \Pr_{\alpha \in \mathbb{F}_r^\times}\!\bigl[\mathrm{top}_j(\alpha i_1) = \mathrm{top}_j(\alpha i_2)\bigr] \;\le\; 2^{-j}.
--      \]
--   3. **Affine coloring:** For any weights $w : \mathbb{F}_2^\varrho \to \mathbb{R}$, the uniform affine sign $\chi_{\phi, b_0}(i) = (-1)^{\phi \cdot i \oplus b_0}$ satisfies exact second-moment isometry $\mathbb{E}_{\phi, b_0}\bigl[(\sum_i w_i \chi_{\phi, b_0}(i))^2\bigr] = \sum_i w_i^2$, and for every $i, \tau \in \mathbb{F}_2^\varrho$, $\Pr_{\phi, b_0}[\phi \cdot \tau = 0 \wedge \phi \cdot i \oplus b_0 = 1] \ge \frac{1}{4}$.
--   4. **Dual-Fourier mixing family $\mathcal{H}$:** Every $\Theta \in \mathcal{H}$ is an XOR-linear bijection on $\mathbb{F}_2^\mu$, and for every $g : \mathbb{F}_2^\mu \to \mathbb{R}$ and $k \in \{\mu - \varrho, \dots, \mu - 1\}$ ($d := \mu - k$),
--      \[
--        \mathbb{E}_{\Theta \in \mathcal{H}}[V_k(\Theta)] \;\le\; \Bigl(1 + \frac{2^d}{2r}\Bigr)\sum_x g(x)^2,
--        \qquad
--        \mathbb{E}_{\Theta \in \mathcal{H}}[U_k(\Theta)] \;\le\; 2^{-k}\Bigl(\sum_x g(x)\Bigr)^2 + \frac{2^d}{2r}\sum_x g(x)^2.
--      \]
--
--   These explicit bitmask families are shared verbatim between the probabilistic analysis of Proposition 7.4(1)–(2) and the word-RAM verifier `(H3)`.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Explicit computable mixing families for Proposition 7.4 (Halving pass):**
Pure bitmask `𝔽₂[x]` arithmetic (`polyMulBits`, `polyRemBits`, `polyMulModBits`),
first degree-`d` irreducible polynomial `irredPoly d`, `𝔽_r^×` permutation `alphaPerm`,
affine coloring (`affineColor`, `affineSign`), and explicit dual-Fourier mixing family
`mixThetaIdx` (`explMixNumH μ ϱ ≤ 16 μ² r²`), together with their exact bijectivity,
XOR-linearity, dyadic collision, affine-gap variance, straight-thick, and dual-Fourier
`V_k`/`U_k` expectation bounds. -/
theorem halving_mixing :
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
      match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
      | some c => 2 ^ d + c
      | none => 0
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
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    let affineSign (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : ℝ :=
      if affineColor ϱ φ b₀ i then 1 else -1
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
    -- (1) Irreducible polynomial existence and minimality
    (∀ d : ℕ, 1 ≤ d →
      2 ^ d ≤ irredPoly d ∧ irredPoly d < 2 ^ (d + 1) ∧
      isIrredPolyBits d (irredPoly d) = true ∧
      ∀ Q : ℕ, 2 ^ d ≤ Q → Q < irredPoly d → isIrredPolyBits d Q = false) ∧
    -- (2) `𝔽_r^×` permutation `alphaPerm` and dyadic interval collision bound
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ (α : Fin (2 ^ ϱ - 1)) (i : Fin (2 ^ ϱ)),
        polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 < 2 ^ ϱ) ∧
      (∀ (α : Fin (2 ^ ϱ - 1)) (i₁ i₂ : Fin (2 ^ ϱ)),
        polyMulModBits (irredPoly ϱ) (α.1 + 1) (i₁.1 ^^^ i₂.1) =
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₁.1 ^^^
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₂.1) ∧
      (∀ (α : Fin (2 ^ ϱ - 1)),
        Function.Bijective fun i : Fin (2 ^ ϱ) =>
          (⟨polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 % 2 ^ ϱ,
            Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩ : Fin (2 ^ ϱ))) ∧
      (∀ (j : ℕ), j ≤ ϱ → ∀ (i₁ i₂ : Fin (2 ^ ϱ)), i₁ ≠ i₂ →
        ((Finset.univ.filter fun α : Fin (2 ^ ϱ - 1) =>
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₁.1 >>> (ϱ - j) =
          polyMulModBits (irredPoly ϱ) (α.1 + 1) i₂.1 >>> (ϱ - j)).card : ℝ) /
          ((2 ^ ϱ - 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ)⁻¹)) ∧
    -- (3) Affine coloring variance and straight-thick expectation
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ (w : Fin (2 ^ ϱ) → ℝ),
        (∑ φ : Fin (2 ^ ϱ), ∑ b₀ : Bool,
          (∑ i : Fin (2 ^ ϱ), w i * affineSign ϱ φ.1 b₀ i.1) ^ 2) /
          ((2 * 2 ^ ϱ : ℕ) : ℝ) = ∑ i : Fin (2 ^ ϱ), (w i) ^ 2) ∧
      (∀ (i τ : ℕ), i < 2 ^ ϱ → τ < 2 ^ ϱ →
        (1 / 4 : ℝ) ≤
          ((Finset.univ.filter fun pb : Fin (2 ^ ϱ) × Bool =>
            bitParity ϱ (pb.1.1 &&& τ) = false ∧
            affineColor ϱ pb.1.1 pb.2 i = true).card : ℝ) /
          ((2 * 2 ^ ϱ : ℕ) : ℝ))) ∧
    -- (4) Explicit dual-Fourier mixing family `explMix`
    (∀ (μ ϱ : ℕ), 1 ≤ μ → 1 ≤ ϱ → ϱ ≤ μ →
      1 ≤ explMixNumH μ ϱ ∧ explMixNumH μ ϱ ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)) (x : Fin (2 ^ μ)),
        mixThetaIdx μ ϱ idx.1 x.1 < 2 ^ μ) ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)) (x y : Fin (2 ^ μ)),
        mixThetaIdx μ ϱ idx.1 (x.1 ^^^ y.1) =
          mixThetaIdx μ ϱ idx.1 x.1 ^^^ mixThetaIdx μ ϱ idx.1 y.1) ∧
      (∀ (idx : Fin (explMixNumH μ ϱ)),
        Function.Bijective fun x : Fin (2 ^ μ) =>
          (⟨mixThetaIdx μ ϱ idx.1 x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))) ∧
      (∀ (g : Fin (2 ^ μ) → ℝ) (k : ℕ), μ - ϱ ≤ k → k < μ →
        let d : ℕ := μ - k
        let Vk (idx : Fin (explMixNumH μ ϱ)) : ℝ :=
          ∑ y : Fin (2 ^ k),
            ((∑ x ∈ Finset.univ.filter
                (fun x : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x.1 >>> d = y.1), g x) -
              ((2 ^ k : ℝ)⁻¹) * ∑ x : Fin (2 ^ μ), g x) ^ 2
        let Uk (idx : Fin (explMixNumH μ ϱ)) : ℝ :=
          ∑ y : Fin (2 ^ k),
            ∑ x ∈ Finset.univ.filter
              (fun x : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x.1 >>> d = y.1),
              ∑ x' ∈ (Finset.univ.filter
                (fun x' : Fin (2 ^ μ) => mixThetaIdx μ ϱ idx.1 x'.1 >>> d = y.1)).erase x,
                g x * g x'
        (∑ idx : Fin (explMixNumH μ ϱ), Vk idx) / (explMixNumH μ ϱ : ℝ) ≤
          (1 + (2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2 ∧
        (∑ idx : Fin (explMixNumH μ ϱ), Uk idx) / (explMixNumH μ ϱ : ℝ) ≤
          ((2 ^ k : ℝ)⁻¹) * (∑ x : Fin (2 ^ μ), g x) ^ 2 +
            ((2 ^ d : ℝ) / (2 * (2 ^ ϱ : ℝ))) * ∑ x : Fin (2 ^ μ), (g x) ^ 2)) := by
  sorry

end SimpleOmega94
