-- Prove2me | Theorems.hex_95.hex_d5.Thm_GlobalTheory_LFun_eq_of_satEig_eq
-- name    : GlobalTheory.LFun.eq_of_satEig_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:25:38.768887+00:00
-- url     : https://prove2.me/theorems/95d55dc0-88d2-5cf8-91aa-e72dbdd73ee7
-- title:
--   LFun: eq of sat Eig eq
-- statement:
--   The LFun construction uses the eq of sat Eig eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L89-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L89-L104

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep

theorem GlobalTheory.LFun.eq_of_satEig_eq {q n : ℕ} (hq : q ≠ 0) {B B' : Multiset ℂˣ} (hB : B.card = n) (hB' : B'.card = n)
    (h : ∀ j ≤ n, satEig q n B j = satEig q n B' j) : B = B' := by sorry
