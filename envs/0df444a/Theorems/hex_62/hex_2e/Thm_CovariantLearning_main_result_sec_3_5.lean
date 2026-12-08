-- Prove2me | Theorems.hex_62.hex_2e.Thm_CovariantLearning_main_result_sec_3_5
-- name    : CovariantLearning.main_result_sec_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:04:12.545933+00:00
-- url     : https://prove2.me/theorems/622e1bb0-0913-5d87-8356-8b10455253df
-- title:
--   Main result (Sec. 3.5) — efficient random purification and dilation circuits for permutation symmetry, size O_d(poly(n,k,log δ⁻¹))
-- statement:
--   **Main result of Sec. 3.5** (efficient random purification and dilation for permutation symmetry), arXiv:2609.39280v1, p. 19. For every fixed finite universal gate set and every `d ≥ 2` there are `C, c > 0` such that for all `n, k ≥ 1` and `0 < δ < 1`, for `G = S_k` acting by `π_d` on `(ℂ^d)^{⊗k}`, with circuits of at most `C (n + k + log δ⁻¹ + 2)^c` gates: (a) a circuit channel is within diamond distance `δ` of the random purification circuit of Theorem 4 (Fig. 1); (b) a circuit with `n` parallel calls is within diamond distance `δ` of `Ω_{S_k,n}(Λ)` for every `Λ ∈ PCovChan_{k,d}` (the random dilation superchannel of Theorem 5); (c) the generalized Schur transform `U^{(Wr_n)}_Sch` — realizing `R(w) ≅ ⊕_α γ_α(w) ⊗ 1_{U_α}` with the fixed induced matrices `γ_α` of Eq. (75), built from the local `S_k`-irreps `g_μ` (`μ ⊢_d k`) and the little-group factors in Young's orthogonal form — and its inverse are implemented within operator-norm error `δ`, with output registers `|α⟩, ℂ[P_n], R_n, S_α, U_α` (Eq. (338)).
--
--   Differences from the source:
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - reading: the purification circuit of Fig. 1 with QFT_{Wr_n} in the induced little-group basis of [BPS+26, Sec. 7] (p. 15) → clause (a): the circuit of Fig. 1 (purCircuit) for some complete system of irreducible unitary matrices of Wr_n and a Schur transform adapted to the same matrices; reason: the paper does not reproduce [BPS+26]'s basis for the irreps of Wr_n that do not occur in H^{⊗n}; by Theorem 4 the channel prepares Ω_{S_k,n}(ρ) from ρ^{⊗n} for every such choice
--   - reading: "the Young orthogonal matrix conventions used for the symmetric-group irreps in Ref. [BGO26]" (p. 8) → the classical Young orthogonal form on standard tableaux (stored as Yamanouchi words): s_j v_T = r⁻¹ v_T + √(1 − r⁻²) v_{s_j T}, r = c(j+1) − c(j), content c = column − row; youngOrth is the unique homomorphism with these generators; reason: [BGO26] is not reproduced in the paper; this is the standard convention of the textbooks cited on p. 8 [Ful97, CSST10] and the one in which the one-row diagram (n) is the trivial irrep, consistent with the labelling (16); a different sign or ordering convention only relabels the same orthonormal tableau basis
--   - reading: "a unitary realizing Eqs. (56) and (57), with the fixed induced matrices γ_α of Eq. (75)" (p. 14) → some unitary Usch with Usch R(w) Usch† = ⊕_α γ_α(w) ⊗ 1_{u_α} for the γ_α of Eq. (75) (gammaInd: |p⟩ ↦ |q⟩, U_n(q·g) P_{R_n}(η) ⊗ g_α(η), q = p_{σ·(p⁻¹·λ↑(n))}, η = qσp⁻¹), with existential multiplicity dimensions u_α; the action (56) of V^{⊗n} on U_α is not imposed; reason: for fixed irreducible pairwise inequivalent γ_α, Eq. (57) determines U_Sch up to a unitary on each multiplicity space U_α, and the paper fixes no basis of U_α in this definition; the existential covers exactly that freedom
--   - encoding: the sets P_n, λ↑(n), H_n and the block components η_λ (Eqs. (50)-(52), (58)-(60)) → λ↑(n) by its block property Σ_{l'≺l} n_{l'} ≤ i < Σ_{l'⪯l} n_{l'}; P_n as a subtype of S_n; η_λ as the permutation of Fin n_λ induced on the λ-block; p_λ via Mathlib's stable Tuple.sort; tensor factors of P_{R_n}(η) compared by heterogeneous equality; reason: definitions as printed; Tuple.eq_sort_iff is exactly condition (49) for p⁻¹; the junk branches of the definitions are never reached for η = qσp⁻¹ ∈ H_n
--   - reading: local G-irrep bases of G = S_k on (ℂ^d)^{⊗k} ("the local G-irrep bases fixed above", p. 15; Young–Yamanouchi bases, p. 8) → labels μ ∈ Partition d k (Young diagrams with k boxes, at most d rows), local irreps youngOrth μ on SYT(μ), multiplicities m_μ from some unitary T with T π_d(σ) T† = ⊕_μ g_μ(σ) ⊗ 1_{m_μ}; reason: p. 8 fixes the Young–Yamanouchi basis and Young orthogonal matrices for all symmetric-group irreps; the multiplicities are determined by the decomposition, and γ_α depends only on the local irreps, not on T
--   - reading: "We fix a total order µ1 ≺ · · · ≺ µ|ΛU| on ΛU" (p. 12), for the labels μ ⊢_d k of S_k → μ ≺ μ' lexicographically by row lengths (ord μ = Σ_i μ_i (k+1)^{d−1−i}); reason: the paper allows any fixed order; the lexicographic order is the one an efficient comparator of the row-length registers computes
--   - encoding: "random purification ... can be implemented with a quantum circuit of size O_d(poly(n, k, log δ⁻¹))" and "U_Sch^{(Wr_n)} and its inverse can be implemented ..." (δ the compilation error) → (a) diamond distance ≤ δ to the Fig. 1 circuit; (b) for every Λ ∈ PCovChan_{k,d} the n-slot circuit superchannel is within diamond distance δ of Ω_{S_k,n}(Λ); (c) the generalized Schur transform with the fixed γ_α and its inverse within operator norm δ; inputs in ⌈log₂ d⌉-qubit binary registers; outputs of (c) in the registers |α⟩ (row lengths of α^μ per label in ord order, ⌈log₂(n+1)⌉ bits each), ℂ[P_n] (p(0),…,p(n−1), ⌈log₂ n⌉ bits each), R_n (Yamanouchi words of the local tableaux, ⌈log₂ d⌉ bits per letter), S_α (Yamanouchi words padded to n⌈log₂ m_μ⌉ per label), U_α (an existential injective encoding); reason: explicit rendering of the paragraph's three claims; the paper fixes no bit layout; the free U_α encoding is absorbed by the multiplicity freedom of the generalized Schur transform
--   - reading: n copies and k qudits (no range stated in Sec. 3.5) → n ≥ 1 and k ≥ 1; reason: the Schur transform of Prop. 24 (p. 59), on which the paragraph rests, is stated for n ≥ 1, and the permutation-covariant results (Theorems 10, 12) take k ≥ 1
-- source:
--   arXiv:2609.39280v1, Main result (Sec. 3.5, efficient random purification and dilation for permutation symmetry), p. 19

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix
import Definitions.hex_bf.hex_94.Def_CovariantLearning_YoungOrth

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

open QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-- **Main result of Sec. 3.5** (efficient random purification and dilation for permutation
symmetry), arXiv:2609.39280v1, p. 19. For every fixed finite universal gate set and every `d ≥ 2`
there are `C, c > 0` such that for all `n, k ≥ 1` and `0 < δ < 1`, for `G = S_k` acting by `π_d` on
`(ℂ^d)^{⊗k}`, with circuits of at most `C (n + k + log δ⁻¹ + 2)^c` gates:
(a) a circuit channel is within diamond distance `δ` of the random purification circuit of
Theorem 4 (Fig. 1, for a complete system of irreducible matrices of `Wr_n` and a Schur transform
adapted to it);
(b) a circuit with `n` parallel calls is within diamond distance `δ` of `Ω_{S_k,n}(Λ)` for every
`Λ ∈ PCovChan_{k,d}` (the random dilation superchannel of Theorem 5);
(c) the generalized Schur transform `U^{(Wr_n)}_Sch` and its inverse are implemented within
operator-norm error `δ`: `U^{(Wr_n)}_Sch` realizes `R(w) ≅ ⊕_α γ_α(w) ⊗ 1_{U_α}` with the fixed
induced matrices `γ_α` of Eq. (75), built from the local `S_k`-irreps `g_μ` (`μ ⊢_d k`) in Young's
orthogonal form (labels ordered lexicographically by row lengths) and Young's orthogonal form on
the little-group factors; its output registers are `|α⟩, ℂ[P_n], R_n, S_α, U_α` (Eq. (338)). -/
theorem main_result_sec_3_5 (gs : Set Gate) (hgs : IsFiniteUniversal gs) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ < 1 →
      let b := Nat.clog 2 d
      let hEnc : (Fin n → Fin k → Fin d) → (Fin n × (Fin k × Fin b) → Fin 2) :=
        fun x w => binDigits b (x w.1 w.2.1) w.2.2
      let bound : ℝ := C * (n + k + Real.log (1 / δ) + 2) ^ c
      let ordP : Partition d k → ℕ := fun μ => ∑ i : Fin d, rowsOf μ i * (k + 1) ^ (d - 1 - (i : ℕ))
      -- (a) random purification circuit
      (∃ (Ξ : Type) (_ : Fintype Ξ) (_ : DecidableEq Ξ) (dims u : Ξ → ℕ)
          (η : ∀ ξ, Wr (Equiv.Perm (Fin k)) n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
          (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → Fin k → Fin d) ℂ),
        IsWrIrrepSystem dims η ∧ IsAdaptedSchur (wrRep (permOp k (Fin d)) n) dims u η Usch ∧
        ∃ (a : ℕ) (circ : List (GateApp ((Fin n × (Fin k × Fin b) ⊕ Fin n × (Fin k × Fin b)) ⊕ Fin a))),
          OverGates gs circ ∧ (circ.length : ℝ) ≤ bound ∧
          let encIn : (Fin n → Fin k → Fin d) →
              ((Fin n × (Fin k × Fin b) ⊕ Fin n × (Fin k × Fin b)) ⊕ Fin a → Fin 2) :=
            fun x => Sum.elim (Sum.elim (zeroCfg _) (hEnc x)) (zeroCfg _)
          let encOut : (Fin n → Fin k → Fin d) × (Fin n → Fin k → Fin d) →
              (Fin n × (Fin k × Fin b) ⊕ Fin n × (Fin k × Fin b) → Fin 2) :=
            fun p => Sum.elim (hEnc p.1) (hEnc p.2)
          dDiamondFun (fun X => circChannel circ encIn X)
            (fun X => encMat encOut * purCircuit (permOp k (Fin d)) dims u η Usch X *
              (encMat encOut)ᴴ) ≤ δ) ∧
      -- (b) random dilation superchannel
      (∃ (a : ℕ) (pre post : List (GateApp ((Fin n × (Fin k × Fin b)) ⊕
            ((Fin n × (Fin 2 × (Fin k × Fin b))) ⊕ Fin a)))),
          OverGates gs pre ∧ OverGates gs post ∧ ((pre.length + post.length : ℕ) : ℝ) ≤ bound ∧
          let encOut : (Fin n → (Fin k → Fin d) × (Fin k → Fin d)) × (Fin n → Fin k → Fin d) →
              ((Fin n × (Fin k × Fin b)) ⊕ (Fin n × (Fin 2 × (Fin k × Fin b))) → Fin 2) :=
            fun p => Sum.elim (hEnc p.2) fun w =>
              binDigits b (if w.2.1 = 0 then (p.1 w.1).1 w.2.2.1 else (p.1 w.1).2 w.2.2.1) w.2.2.2
          ∀ Λc ∈ PCovChan k d,
            dDiamondFun (fun X => superChannel pre post Λc (quditsEnc k d) (quditsEnc k d) hEnc X)
              (fun X => encMat encOut * OmegaChan (permOp k (Fin d)) (permOp k (Fin d)) n Λc X *
                (encMat encOut)ᴴ) ≤ δ) ∧
      -- (c) the generalized Schur transform (fixed `γ_α`) and its inverse
      (∃ (mult : Partition d k → ℕ)
          (Tl : Matrix (Σ μ : Partition d k, SYT (rowsOf μ) k × Fin (mult μ)) (Fin k → Fin d) ℂ),
        IsUnitaryMap Tl ∧
        (∀ σ, Tl * permOp k (Fin d) σ * Tlᴴ = Matrix.blockDiagonal' fun μ =>
          youngOrth (rowsOf μ) k σ ⊗ₖ (1 : Matrix (Fin (mult μ)) (Fin (mult μ)) ℂ)) ∧
        ∃ (u : MultiPart mult n → ℕ)
          (Usch : Matrix (Σ α : MultiPart mult n,
              GIdx (fun μ : Partition d k => SYT (rowsOf μ) k) ordP α × Fin (u α))
            (Fin n → Fin k → Fin d) ℂ),
          IsAdaptedSchurDep (wrRep (permOp k (Fin d)) n)
            (fun α => gammaInd (fun μ : Partition d k => youngOrth (rowsOf μ) k) ordP α) u Usch ∧
          ∃ (bU N : ℕ) (encU : ∀ α, Fin (u α) → (Fin bU → Fin 2))
              (c₁ c₂ : List (GateApp (Fin N))),
            (∀ α, Function.Injective (encU α)) ∧ OverGates gs c₁ ∧ OverGates gs c₂ ∧
            (c₁.length : ℝ) ≤ bound ∧ (c₂.length : ℝ) ≤ bound ∧
            let Ein := encMat (fun x : Fin n → Fin k → Fin d =>
              blocksCfg N (List.ofFn fun j => (List.ofFn fun i => bitsList (binEnc d (x j i))).flatten))
            let Ew := encMat (schurOutCfg N ordP
              (fun (μ : Partition d k) (y : SYT (rowsOf μ) k) => encSYT (k * Nat.clog 2 d) y) encU)
            opNorm (circU c₁ * Ein - Ew * Usch) ≤ δ ∧ opNorm (circU c₂ * Ew - Ein * Uschᴴ) ≤ δ) := by sorry

end CovariantLearning
