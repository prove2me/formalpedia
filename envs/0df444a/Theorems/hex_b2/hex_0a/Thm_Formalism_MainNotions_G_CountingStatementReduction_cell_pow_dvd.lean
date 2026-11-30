-- Prove2me | Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_CountingStatementReduction_cell_pow_dvd
-- name    : Formalism.MainNotions.G.CountingStatementReduction.cell_pow_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:09.327085+00:00
-- url     : https://prove2.me/theorems/b20a8778-4714-520c-8f57-e305d379e341
-- title:
--   Counting Statement Reduction: cell pow dvd
-- statement:
--   The Counting Statement Reduction construction uses the cell pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L652-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L652-L663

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
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.cell_pow_dvd (q : MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (hq : Prime q)
    (hq1 : ¬ IsUnit (evOne O (n + 1) q)) (e : ℕ) (f : GLCoord O (n + 1))
    (h : algebraMap (GLCoord O (n + 1)) (CA O n) (algebraMap _ (GLCoord O (n + 1)) q) ^ e ∣
      algebraMap (GLCoord O (n + 1)) (CA O n) f) :
    algebraMap _ (GLCoord O (n + 1)) q ^ e ∣ f := by sorry
