-- Prove2me | Theorems.hex_9f.hex_d4.Thm_Formalism_MainNotions_G_CountingStatementReduction_shareB_eq
-- name    : Formalism.MainNotions.G.CountingStatementReduction.shareB_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:51:11.822988+00:00
-- url     : https://prove2.me/theorems/9fd421b5-e00a-5dfc-bc02-1d4d064aa12b
-- title:
--   Counting Statement Reduction: share B eq
-- statement:
--   The Counting Statement Reduction construction uses the share B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3145-L3158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3145-L3158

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
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.shareB_eq {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst} (hrk : RestRk C0 CE1 CE2 X)
    (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (aTop : Fin X.s → ℕ)
    (ha : aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA)) (aPlus : ℕ) (hp : aPlus ∈ X.winA) :
    shareB C0 CE1 CE2 X g aTop aPlus = (keptSum C0 CE1 CE2 X (g aTop aPlus) aTop : ℝ) /
      (keptSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X aTop aPlus) aTop : ℝ) := by sorry
