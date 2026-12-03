-- Prove2me | Theorems.hex_7c.hex_bb.Thm_Formalism_MainNotions_G_CountingStatementReduction_res_sat
-- name    : Formalism.MainNotions.G.CountingStatementReduction.res_sat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:11.832657+00:00
-- url     : https://prove2.me/theorems/7cbb4009-cab6-5b11-8b32-15efde955b27
-- title:
--   Counting Statement Reduction: res sat
-- statement:
--   The Counting Statement Reduction construction uses the res sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L854-L910
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L854-L910

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.res_sat (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (r : ℕ) (c : ℤ)
    (ka : Fin (r + 1) → ℤ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) (hf : f ∈ HB O (r + 1) c ka) (a : O)
    (F : MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) (ha : a ≠ 0)
    (hF : evalG (R := O) (resMat O r) hM f = algebraMap O _ a * F) :
    ∃ f' ∈ HB O (r + 1) c ka, evalG (R := O) (resMat O r) hM f' = F := by sorry
