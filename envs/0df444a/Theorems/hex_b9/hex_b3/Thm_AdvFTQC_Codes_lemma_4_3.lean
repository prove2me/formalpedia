-- Prove2me | Theorems.hex_b9.hex_b3.Thm_AdvFTQC_Codes_lemma_4_3
-- name    : AdvFTQC.Codes.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:37.297554+00:00
-- url     : https://prove2.me/theorems/b9b3d7bb-d13f-59e7-bba6-a875bb81fe6b
-- title:
--   Lemma 4.3 — swapping $C_X$ and $C_Z$ gives the code with $\ell_i\mapsto n_i+k_i-\ell_i$
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $u$ a positive integer, and $(\ell_i,A_i,E_i,\beta_i)_{i\in[u]}$ data as in Definition 4.1 ($\ell_i$ positive, $A_i\cap E_i=\emptyset$, $|A_i|\le\ell_i\le|E_i|$, $\beta_i\in(F^*)^{E_i}$). Write $n_i=|E_i|$ and $k_i=|A_i|$, and let $(C_X,C_Z)=C(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$. Then there exist $\beta'_i\in(F^*)^{E_i}$, $i\in[u]$, such that
--   $$(C_Z,C_X)=C\big(q,u,(n_i+k_i-\ell_i,A_i,E_i,\beta'_i)_{i\in[u]}\big).$$
--
--   Differences from the source:
--   - encoding: $[u]$ with $u$ a positive integer → `Fin u` with `0 < u` (indices from $0$); reason: relabelling; same instances.
--   - encoding: the data of Definition 4.1 → a `PolyEvalData` record with the hypothesis `WellDefined`, and $n_i+k_i-\ell_i$ → the natural-number expression `(E i).card + (A i).card - ℓ i`; reason: the subtraction does not truncate because $\ell_i\le n_i$; same instances.
--   - reading: "$(C_Z,C_X)=C(q,u,(n_i+k_i-\ell_i,\dots))$" → equality of $(C_Z,C_X)$ with the pair of codes given by Definition 4.1's formulas for the new data, without a separate conclusion that the new data satisfy Definition 4.1's hypotheses; reason: the conditions $A_i\cap E_i=\emptyset$ and $|A_i|\le n_i+k_i-\ell_i\le|E_i|$ follow from the hypotheses, and $\beta'_i\in(F^*)^{E_i}$ is concluded. Positivity of $n_i+k_i-\ell_i$ fails exactly when $k_i=0$ and $\ell_i=n_i$. There the paper's expression is still given by the same formulas and the equality holds, so the statement keeps that case rather than excluding it.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 4.3, p. 34

import Mathlib
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

namespace AdvFTQC.Codes

/-- **Lemma 4.3** (arXiv:2608.16857v2, p. 34). For a polynomial evaluation subsystem product
code `(C_X, C_Z) = C(q, u, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ [u]})` (data as in Definition 4.1, with
`nᵢ = |Eᵢ|`, `kᵢ = |Aᵢ|`), there exist `β'ᵢ ∈ (F_q^*)^{Eᵢ}` for `i ∈ [u]` such that
`(C_Z, C_X) = C(q, u, (nᵢ + kᵢ − ℓᵢ, Aᵢ, Eᵢ, β'ᵢ)_{i ∈ [u]})`. -/
theorem lemma_4_3 {F : Type*} [Field F] [Fintype F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined) :
    ∃ β' : ∀ i, D.E i → F, (∀ i x, β' i x ≠ 0) ∧
      ({ D with ℓ := fun i => (D.E i).card + (D.A i).card - D.ℓ i, β := β' } :
          PolyEvalData F (Fin u)).code = ⟨D.code.CZ, D.code.CX⟩ := by sorry

end AdvFTQC.Codes
