-- Prove2me | Theorems.hex_71.hex_a8.Thm_GlobalTheory_TwU_LowF_lowBound_of_series_bound_one_place
-- name    : GlobalTheory.TwU.LowF.lowBound_of_series_bound_one_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:45:46.492674+00:00
-- url     : https://prove2.me/theorems/71a8f2cb-aade-5b7a-b36e-cf0f633d90b9
-- title:
--   Low F: low Bound of series bound one place
-- statement:
--   The Low F construction uses the low Bound of series bound one place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalModelBoundPlaceOverSecondEmbedding.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalModelBoundPlaceOverSecondEmbedding.lean#L51-L64

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_65.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterCoordinatesSeriesOnePlaceStatement
import Definitions.hex_b6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundOverSecondEmbeddingAnyBasePointStatement
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockRowsOfFillsStatement
import Definitions.hex_67.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ServedPrimePropertiesStatement
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorLowerBoundOfPlaceBoundWittStatement
import Definitions.hex_a3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstCoordZA
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalModelBoundPlaceOverSecondEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LowF

theorem GlobalTheory.TwU.LowF.lowBound_of_series_bound_one_place {p : ℕ} [Fact p.Prime] (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p)) (j : ℕ) (v : X.Pl)
    [NeZero (X.G.P.n' v)] (nu : ZMod (X.G.P.n' v) → YoungDiagram) (g : ℝ)
    (hcc : MvPowerSeries.constantCoeff be = 0)
    (hnu : ∀ s r, (((nu s).rowLen r : ℕ) : ℤ) = X.nuv v (j + 1) (toFin s) (r + 1))
    (hK : ∀ U : MvPowerSeries (Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) ⊕
        Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) (K0 p), IntS p (inParam p U) →
      product_zeroth_first_parts.KvalGe (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) p nu
        (MvPowerSeries.map (Formalism.L2.G.Pend.k0ToC p) (inLetters (thOne (X.om v) be U))) g) :
    IsPlaceCofactorValuationLowerBound X be j v g := by sorry
