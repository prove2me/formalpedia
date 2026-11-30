-- Prove2me | Theorems.hex_b4.hex_26.Thm_Formalism_MainNotions_G_CountingStatementReduction_rank_pi_dom
-- name    : Formalism.MainNotions.G.CountingStatementReduction.rank_pi_dom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:32:06.917543+00:00
-- url     : https://prove2.me/theorems/b426bfb8-442d-5cd9-8690-5c5f3c562a11
-- title:
--   Counting Statement Reduction: rank pi dom
-- statement:
--   The Counting Statement Reduction construction uses the rank pi dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2568-L2584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2568-L2584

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
variable {O : Type} [CommRing O] [IsDomain O]
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.rank_pi_dom (ι : Type) [Finite ι] : ∀ (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module O (M i)],
    Module.rank O (∀ i, M i) = ∑ᶠ i, Module.rank O (M i) := by sorry
