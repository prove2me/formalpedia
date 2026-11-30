-- Prove2me | Theorems.hex_93.hex_a2.Thm_GlobalTheory_UnitaryTheta_det_of_eigen
-- name    : GlobalTheory.UnitaryTheta.det_of_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:02.332458+00:00
-- url     : https://prove2.me/theorems/93a229d8-2f69-57b1-81b1-06b66abee757
-- title:
--   Unitary Theta: det of eigen
-- statement:
--   The Unitary Theta construction uses the det of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaussianUnitary.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaussianUnitary.lean#L27-L35

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_52.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisEigenOfInnerMap
import Definitions.hex_77.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralCexpGaussianPlaneStatement
import Definitions.hex_b6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.UnitaryTheta

theorem GlobalTheory.UnitaryTheta.det_of_eigen {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : Module.Basis (Fin n) ℂ V) (b : V →ₗ[ℂ] V) (l : Fin n → ℂ) (hl : ∀ i, b (e i) = l i • e i) :
    LinearMap.det b = ∏ i, l i := by sorry
