-- Prove2me | Theorems.hex_da.hex_95.Thm_Formalism_MainNotions_G_CountingStatementReduction_keptSum_eq_sum
-- name    : Formalism.MainNotions.G.CountingStatementReduction.keptSum_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:50.05969+00:00
-- url     : https://prove2.me/theorems/da955c2f-eb13-5c3a-8eea-49e36fd76e8b
-- title:
--   Counting Statement Reduction: kept Sum eq sum
-- statement:
--   The Counting Statement Reduction construction uses the kept Sum eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2970-L2982
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2970-L2982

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

theorem Formalism.MainNotions.G.CountingStatementReduction.keptSum_eq_sum {aTop : Fin X.s → ℕ} (hfin : {b | Kept X.p X.r (X.S C0 CE1 CE2) aTop b}.Finite)
    (f : SegBlock X.s X.r → ℕ) : keptSum C0 CE1 CE2 X f aTop = ∑ b ∈ hfin.toFinset, f b := by sorry
