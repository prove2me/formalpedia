-- Prove2me | Theorems.hex_9f.hex_6c.Thm_Formalism_MainNotions_G_CountingStatementReduction_oPlus_le
-- name    : Formalism.MainNotions.G.CountingStatementReduction.oPlus_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:07.243445+00:00
-- url     : https://prove2.me/theorems/9f6c6b70-e45c-5ac7-84f9-400dc859b0e0
-- title:
--   Counting Statement Reduction: o Plus le
-- statement:
--   The Counting Statement Reduction construction uses the o Plus le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1556-L1584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1556-L1584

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.oPlus_le (hK : Kept p r S aTop b) (hp : 1 ≤ p) (hE0 : 0 ≤ S.E0) (hLa0 : 0 ≤ S.La)
    (hLa : S.La / ((r : ℝ) + 1) + 4 / (p : ℝ) ^ 2 ≤ 1) (B : ℝ) (hB : ∀ i, (S.bTop i : ℝ) ≤ B)
    (hBp : (S.bPlus : ℝ) ≤ B) : (b.oPlus : ℝ) ≤ S.a + s * B + 2 * S.a * s + B := by sorry
