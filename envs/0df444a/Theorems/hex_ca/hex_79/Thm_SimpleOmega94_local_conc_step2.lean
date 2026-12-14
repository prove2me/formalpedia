-- Prove2me | Theorems.hex_ca.hex_79.Thm_SimpleOmega94_local_conc_step2
-- name    : SimpleOmega94.local_conc_step2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T15:26:13.335504+00:00
-- url     : https://prove2.me/theorems/ca79f63e-e997-5e86-a2fd-188af8e050e7
-- title:
--   Bit-coding, Pfaffian planting span, fixed field k1, and planting comparison (Lemma 7.5, Step 2)
-- statement:
--   **Lemma 7.5 — Step 2 (Bit-Coding, Pfaffian Planting Span, Fixed Extension Field $k_1$, and Twin-Paired Planting Comparison):**
--
--   Over a prime field $\mathbb{F}_p$ with $F := \overline{\mathbb{F}_p}$, assuming spectral-space embedding (`hEmbed`) and Corollary 5.3 (`hL1Energy`, prescribed $L^1$ widths for Cauchy-pairing direct sums) over $F$, we establish the four algebraic and spectral-space planting components of Lemma 7.5:
--
--   1. **Bit-coding and dimension growth:** There exists $C_{\mathrm{bit}} \ge 1$ such that $\dim V_m^{(r)} \le 2^{3\sqrt{rm} + 3}$ for all $r, m$, every odd-part strict partition $I \in \mathrm{StrictPart}(m)$ obeys $|I|^2 \le m$, and every $q \ge 0$ admits an even energy $m \le C_{\mathrm{bit}}(q^2 + 1)$ ($m = 0$ if $q = 0$) with $\dim V_m \ge 2^q$.
--   2. **Pfaffian planting span:** Over any field $K$, for $s, M_{\mathrm{gen}} \ge 1$, $\nu = s M_{\mathrm{gen}}$, and disjoint distinct points $z_1, \dots, z_s$ and $\xi_1, \dots, \xi_\nu$, every multilinear functional $L$ on $\prod_{i=1}^s \mathrm{StrictPart}(h_i)$ ($h_i < 2 M_{\mathrm{gen}}$, $\sum_i h_i$ even) lies in the span of even-cardinality $\psi_0$-insertions at $\xi_1, \dots, \xi_\nu$ of cardinality $\le \sum_i \lfloor\sqrt{h_i}\rfloor$.
--   3. **Constant-size finite field $k_1 / \mathbb{F}_p$:** Every $M_{\mathrm{pts}} \ge 0$ embeds injectively into a finite extension $k_1 / \mathbb{F}_p$ of degree $[k_1 : \mathbb{F}_p] \le \log_p(M_{\mathrm{pts}} + 2) + 2$.
--   4. **Uniform twin-paired planting comparison over $k_1$:** For every $\nu > 1$, there exists $b_0 \ge 1$ such that for all $b \ge b_0$:
--      - *(4a)* Every incidence type $\tau : \mathrm{Fin}\,\nu \to \{0, \dots, b\}$ with $\sum_\kappa \tau_\kappa \le b N_{\mathrm{gen}}$ admits weights $u_\kappa \in [\frac{1}{\nu}, 2]$ with $\binom{b}{\tau_\kappa} \le 2^{b u_\kappa}$ and $\sum_\kappa u_\kappa \le 3 + (2 + \log_2 \nu) N_{\mathrm{gen}}$.
--      - *(4b)* Over any finite extension $k_1 / \mathbb{F}_p$ with distinct $z_1, \dots, z_\nu \in k_1$, there is a uniform $N_{\max} \ge 1$ such that every $d$-fold block power $J_\tau^{\otimes d}$ restricts to a sum of at most $N_{\max}$ local linear transformations of the twin-paired $d$-species Cauchy-pairing direct sum $\bigoplus_{h} \bigl(C(h; z) \otimes C(h; z)\bigr)$ with $h_\kappa \le \lfloor 2(b \cdot 2\ln 2 \cdot u_\kappa / c_0)^2 \rfloor$:
--        \[
--          \prod_{r=1}^d c_J(\mathrm{idx}_{\bullet, r}) \;=\; \sum_{s=1}^{N_{\max}} \sum_h \sum_{w_0, w_1} \Bigl(\prod_{\kappa=1}^\nu L_\kappa(s, h, w_{0,\kappa}, w_{1,\kappa}, \mathrm{idx}_\kappa)\Bigr) \prod_{r=1}^d \operatorname{Pf}(w_{0,r})\,\operatorname{Pf}(w_{1,r}).
--        \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 2 (Bit-coding, Pfaffian planting span, fixed field `k₁`, and planting
comparison via Corollary 5.3 + strict comparison):**
Packages all algebraic and spectral-space planting tools needed by `local_arity_concentration`:
1. Even-energy bit-coding in `StrictPart m` (`≤ C_bit (q² + 1)`) and `r`-species width bound
   `strictPartPowDim r m ≤ 2 ^ (3 √(r m) + 3)` plus `|I|² ≤ m`.
2. Confluent Cauchy invertibility and `pfaffian_planting_span` over any field `K`.
3. Fixed constant-size finite extension `k₁ / ZMod p` with `M_pts` distinct points and
   `[k₁ : ZMod p] ≤ log_p (M_pts + 2) + 2`.
4. Uniform planting comparison over any finite extension `k₁ / ZMod p`: for `b ≥ b₀(p, ν)`,
   elementary binomial weights `u_κ ∈ [1/ν, 2]` with `∑ u_κ ≤ 3 + (2 + log₂ ν) N_gen`, and a
   uniform `N_max ≥ 1` (independent of `d, τ, c_J`) decoupling every `d`-fold block power
   `J_τ^{⊗ d}` into `≤ N_max` sums of local linear maps `L_κ` on `d`-species Cauchy pairings
   `C(h_r; z)` with `h_r κ ≤ ⌊2 (b · (2 ln 2 · u_κ) / c₀)²⌋`. -/
theorem local_conc_step2
    (p : ℕ) [Fact (Nat.Prime p)]
    (hEmbed :
      ∀ (d : ℕ) (hd : 1 < d) (P : Price (AlgebraicClosure (ZMod p)) d hd),
        ∃ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
          (instS : SquaredMidpointSpace X.carrier),
          @SquaredMidpointSpace.seg X.carrier _ instS = X.seg ∧
          ∃ ι : Fin d → X.carrier,
            ∀ T : MME.TensorObj (AlgebraicClosure (ZMod p)) d, T.t ≠ 0 →
              (X.price hd ι).eval T = P.eval T)
    (hL1Energy :
      ∀ (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max ε : ℝ),
        0 ≤ Δ₀ → 0 < u_min → u_min ≤ u_max → 0 < ε →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
            [SquaredMidpointSpace X.carrier],
            SquaredMidpointSpace.seg = X.seg →
            ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
            ∀ (u : Fin k → ℝ), (∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) →
            ∀ (z : Fin k → AlgebraicClosure (ZMod p)), Function.Injective z →
            ∀ (N : ℕ), N₀ ≤ N →
              let M_bd : ℕ := Nat.ceil (2 * ((N : ℝ) * u_max / lambdaConst) ^ 2)
              let H_set : Finset (Fin k → Fin (M_bd + 1)) :=
                Finset.univ.filter (fun h =>
                  (cauchyTensorObj (AlgebraicClosure (ZMod p)) z (fun i => (h i).1)).t ≠ 0 ∧
                  ∀ i : Fin k, normWidth N (h i).1 ≤ u i)
              let A_N : MME.TensorObj (AlgebraicClosure (ZMod p)) k :=
                (H_set.toList.map (fun h =>
                  cauchyTensorObj (AlgebraicClosure (ZMod p)) z (fun i => (h i).1))).foldr
                  MME.TensorObj.add MME.TensorObj.zeroObj
              H_set.Nonempty ∧
              A_N.t ≠ 0 ∧
              |(X.price hk x).eval A_N / (N : ℝ) -
                sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) }| ≤ ε) :
    -- (1) Bit-coding and dimension bounds from `lambda_dim_growth`
    (∃ C_bit : ℕ, 1 ≤ C_bit ∧
      (∀ r m : ℕ, strictPartPowDim r m ≤ 2 ^ (3 * Nat.sqrt (r * m) + 3)) ∧
      (∀ q : ℕ, ∃ m : ℕ, m % 2 = 0 ∧ (q = 0 → m = 0) ∧ m ≤ C_bit * (q ^ 2 + 1) ∧
        2 ^ q ≤ strictPartDim m) ∧
      (∀ (m : ℕ) (I : StrictPart m), I.1.card ^ 2 ≤ m)) ∧
    -- (2) Pfaffian planting span over any field `K`
    (∀ (K : Type) [Field K] (s M_gen : ℕ), 1 ≤ s → 1 ≤ M_gen →
      let ν := s * M_gen
      ∀ (z : Fin s → K) (ξ : Fin ν → K),
        Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
        ∀ (h : Fin s → ℕ), (∀ i, h i < 2 * M_gen) → (∑ i : Fin s, h i) % 2 = 0 →
        ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
          ∃ α : Finset (Fin ν) → K,
            (∀ T : Finset (Fin ν), α T ≠ 0 →
              T.card ≤ (∑ i : Fin s, Nat.sqrt (h i)) ∧ T.card % 2 = 0) ∧
            ∀ I : ∀ i : Fin s, StrictPart (h i),
              L I = ∑ T : Finset (Fin ν), α T *
                pfaffianList (cauchyPairEntry (Fin.append z ξ))
                  (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                    (List.finRange s).flatMap fun i =>
                      ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) ∧
    -- (3) Fixed constant-size finite extension `k₁ / ZMod p` with `M_pts` distinct points
    (∀ M_pts : ℕ,
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (pts : Fin M_pts → k₁),
        Function.Injective pts ∧ Module.finrank (ZMod p) k₁ ≤ Nat.log p (M_pts + 2) + 2) ∧
    -- (4) Planting comparison over any finite extension `k₁ / ZMod p`
    (∀ (ν : ℕ), 1 < ν →
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧
        ∀ (b : ℕ), b₀ ≤ b →
          -- (4a) Elementary binomial weights
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) ∧
          -- (4b) Uniform planting comparison over `k₁`
          (∀ (k₁ : Type) [Field k₁] [Fintype k₁] [Algebra (ZMod p) k₁]
              (z : Fin ν → k₁), Function.Injective z →
            ∃ N_max : ℕ, 1 ≤ N_max ∧
              ∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
                (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
                (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
                ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁) (d : ℕ), 1 ≤ d →
                  let M_κ : Fin ν → ℕ := fun κ =>
                    Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
                  ∃ L : ∀ κ : Fin ν, Fin N_max →
                      ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                        (∀ r : Fin d, StrictPart (h r κ).1) →
                        (∀ r : Fin d, StrictPart (h r κ).1) →
                        (Fin d → Fin (Nat.choose b (τ κ).1)) → k₁,
                    ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                      (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                        ∑ s : Fin N_max,
                          ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                            ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                              ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                                (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                                (∏ r : Fin d,
                                  pfaffianList (cauchyPairEntry z)
                                    (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                                  pfaffianList (cauchyPairEntry z)
                                    (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))) := by
  sorry

end SimpleOmega94
