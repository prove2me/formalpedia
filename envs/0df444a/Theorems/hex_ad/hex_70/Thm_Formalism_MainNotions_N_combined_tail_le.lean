-- Prove2me | Theorems.hex_ad.hex_70.Thm_Formalism_MainNotions_N_combined_tail_le
-- name    : Formalism.MainNotions.N.combined_tail_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:38.444782+00:00
-- url     : https://prove2.me/theorems/ad70e968-c8b3-5b5b-af37-bf0ab2e85931
-- title:
--   N: combined tail le
-- statement:
--   The N construction uses the combined tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L260-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L260-L297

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

theorem Formalism.MainNotions.N.combined_tail_le {D : D7} (L : SizeData₂ D) (hs : SizesAt L) (c o : ℝ) (hc : 0 < c) (ho : |o| ≤ 1 / 16)
    (hx2 : 2 ≤ L.sc.x) :
    0 ≤ Formalism.MainNotions.ArithmeticCylinders.br2 D c o ∧ Formalism.MainNotions.ArithmeticCylinders.br2 D c o ≤
      128 * L.sc.x ^ 29 * Real.exp (-(4 * L.sc.x ^ L.sc.eps)) +
      4 * L.sc.x ^ 6 * Real.exp (-(1 * L.sc.x ^ (L.sc.ez / 5 - L.sc.ez / 100))) +
      2 * L.sc.x ^ 5 * Real.exp (-(Real.log (16 / 15) * L.sc.x ^ (1 : ℝ))) +
      1 * L.sc.x ^ 0 * Real.exp (-(c / 3 * L.sc.x ^ (1 : ℝ))) := by sorry
