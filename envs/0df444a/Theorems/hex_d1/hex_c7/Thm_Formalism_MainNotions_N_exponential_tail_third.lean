-- Prove2me | Theorems.hex_d1.hex_c7.Thm_Formalism_MainNotions_N_exponential_tail_third
-- name    : Formalism.MainNotions.N.exponential_tail_third
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:51.421018+00:00
-- url     : https://prove2.me/theorems/d1c7f6a3-5775-56fb-b1df-8140c8273c08
-- title:
--   N: exponential tail third
-- statement:
--   The N construction uses the exponential tail third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L132-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L132-L158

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

theorem Formalism.MainNotions.N.exponential_tail_third (x o r : ℝ) (f : ℕ) (hx0 : 0 < x) (ho : |o| ≤ 1 / 16) (hxf : x ≤ (f : ℝ))
    (hr_hi : r ≤ 2 * x ^ 5) :
    r * (7 / 8 + o) ^ f ≤ 2 * x ^ 5 * Real.exp (-(Real.log (16 / 15) * x ^ (1 : ℝ))) := by sorry
