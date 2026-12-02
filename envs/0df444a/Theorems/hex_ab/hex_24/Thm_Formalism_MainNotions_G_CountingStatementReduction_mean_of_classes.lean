-- Prove2me | Theorems.hex_ab.hex_24.Thm_Formalism_MainNotions_G_CountingStatementReduction_mean_of_classes
-- name    : Formalism.MainNotions.G.CountingStatementReduction.mean_of_classes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:42:02.563648+00:00
-- url     : https://prove2.me/theorems/ab2466a9-aae5-4a78-a2d5-0595fa9fe412
-- title:
--   Counting Statement Reduction: mean of classes
-- statement:
--   The Counting Statement Reduction construction uses the mean of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3096-L3121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3096-L3121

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
variable (C0 CE1 CE2 X)
variable {C0 CE1 CE2 X}
open Classical
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.mean_of_classes {D : Formalism.BasicNotions.D7} {CYb Cde Ck CD Cb Cc : ℝ} (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (h11 : adm11 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X)
    (hfin : ∀ aTop : Fin X.s → ℕ, {b | Kept X.p X.r (X.S C0 CE1 CE2) aTop b}.Finite)
    (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hC5 : DigitClassDimensionComparison C0 CE1 CE2 X g ε) (hFlat : RestFlat C0 CE1 CE2 X K) :
    meanBox X (fun aTop aPlus => (keptSum C0 CE1 CE2 X (g aTop aPlus) aTop : ℝ) /
      (keptSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X aTop aPlus) aTop : ℝ)) ≤ 2 * ε * K := by sorry
