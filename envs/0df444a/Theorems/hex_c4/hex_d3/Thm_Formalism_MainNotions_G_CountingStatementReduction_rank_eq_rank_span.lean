-- Prove2me | Theorems.hex_c4.hex_d3.Thm_Formalism_MainNotions_G_CountingStatementReduction_rank_eq_rank_span
-- name    : Formalism.MainNotions.G.CountingStatementReduction.rank_eq_rank_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:32:06.593639+00:00
-- url     : https://prove2.me/theorems/c4d34910-0326-5dc0-b90d-1c8f0d8f0672
-- title:
--   Counting Statement Reduction: rank eq rank span
-- statement:
--   The Counting Statement Reduction construction uses the rank eq rank span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3655-L3658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3655-L3658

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {V : Type} [AddCommGroup V] [Module O V] [Module (KK O) V]
  [IsScalarTower O (KK O) V]
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.rank_eq_rank_span (M : Submodule O V) :
    Module.rank O M = Module.rank (KK O) (Submodule.span (KK O) (M : Set V)) := by sorry
