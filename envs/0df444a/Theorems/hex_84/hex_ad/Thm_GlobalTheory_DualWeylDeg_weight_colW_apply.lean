-- Prove2me | Theorems.hex_84.hex_ad.Thm_GlobalTheory_DualWeylDeg_weight_colW_apply
-- name    : GlobalTheory.DualWeylDeg.weight_colW_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:52:59.923696+00:00
-- url     : https://prove2.me/theorems/84ad1acd-1dfd-56ee-9336-ca39dcf2f032
-- title:
--   Dual Weyl Deg: weight col W apply
-- statement:
--   The Dual Weyl Deg construction uses the weight col W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeLeOfMemDualWeylLattice.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeLeOfMemDualWeylLattice.lean#L7-L18

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLattice
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.DualWeylDeg

theorem GlobalTheory.DualWeylDeg.weight_colW_apply {N : ℕ} (m : Fin N × Fin N →₀ ℕ) (t : Fin N) :
    (Finsupp.weight (colW N N) m) t = ∑ a : Fin N, m (a, t) := by sorry
