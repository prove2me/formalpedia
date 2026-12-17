-- Prove2me | Theorems.hex_cf.hex_dc.Thm_ContractMechDesigner_lemma_C_4
-- name    : ContractMechDesigner.lemma_C_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:50.654488+00:00
-- url     : https://prove2.me/theorems/cfdca5d3-7ffa-5605-810d-eabbb36a6358
-- title:
--   Lemma C.4 — contracted contributions inherit regularity and MHR
-- statement:
--   For a contract $t\in\mathbb R^m_+$ and an agent $i$, $F_{t,i}$ is regular if and only if $F_i$ is regular, and $F_{t,i}$ is MHR if and only if $F_i$ is MHR.
--
--   Differences from the source:
--   none.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.4, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.4, p. 32 (PDF 33): for a contract `t ∈ ℝ^m_+` and an agent `i`, the contracted
contribution distribution `F_{t,i}` is regular (resp. MHR) if and only if the contribution
distribution `F_i` is regular (resp. MHR). -/
theorem lemma_C_4 {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (ht : IsContract t) (i : Fin n) :
    (IsRegular (contractedLaw I t i) ↔ IsRegular (contribLaw I i)) ∧
      (IsMHR (contractedLaw I t i) ↔ IsMHR (contribLaw I i)) := by sorry

end ContractMechDesigner
