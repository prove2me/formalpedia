-- Prove2me | Theorems.hex_58.hex_95.Thm_Formalism_MainNotions_G_CountingStatementReduction_rankOnDigits_eq
-- name    : Formalism.MainNotions.G.CountingStatementReduction.rankOnDigits_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:31:41.849731+00:00
-- url     : https://prove2.me/theorems/58957222-d10f-52ca-9303-06e52befb238
-- title:
--   Counting Statement Reduction: rank On Digits eq
-- statement:
--   The Counting Statement Reduction construction uses the rank On Digits eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3027-L3030
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3027-L3030

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.rankOnDigits_eq (aT' : Fin X.L.n' → ℕ) (rz ry : Fin X.s → Fin (X.r + 1) → ℕ) :
    Formalism.MainNotions.ColumnSystems.rankOnDigits X.O C0 CE1 CE2 (X.LA aT') X.j X.m rz ry =
      clSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X (segATop X.L.TT aT' X.j) (segAPlus X.L.TT aT' X.j))
        (segATop X.L.TT aT' X.j) (rz, ry) := by sorry
