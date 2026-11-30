-- Prove2me | Theorems.hex_70.hex_d6.Thm_Formalism_MainNotions_N_exponential_tail_fourth
-- name    : Formalism.MainNotions.N.exponential_tail_fourth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:50.526162+00:00
-- url     : https://prove2.me/theorems/70d6f9ad-8da4-5ee6-9513-656ed196497d
-- title:
--   N: exponential tail fourth
-- statement:
--   The N construction uses the exponential tail fourth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L106-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L106-L130

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology

theorem Formalism.MainNotions.N.exponential_tail_fourth (x c f r : ℝ) (hx2 : 2 ≤ x) (hc : 0 < c) (hf_lo : 2 * x ^ 2 ≤ f) (hr_hi : r ≤ 2 * x ^ 5)
    (hr2 : 2 ≤ r) :
    Real.exp (-(c * f / Real.log r)) ≤ 1 * x ^ 0 * Real.exp (-(c / 3 * x ^ (1 : ℝ))) := by sorry
