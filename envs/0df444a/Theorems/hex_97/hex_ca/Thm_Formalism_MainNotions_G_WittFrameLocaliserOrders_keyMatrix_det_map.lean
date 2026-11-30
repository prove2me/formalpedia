-- Prove2me | Theorems.hex_97.hex_ca.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_det_map
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_det_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:11:54.649629+00:00
-- url     : https://prove2.me/theorems/97caf062-458e-4764-b2ce-112a4af61850
-- title:
--   Witt Frame Localiser Orders: key Matrix det map
-- statement:
--   The Witt Frame Localiser Orders construction uses the key Matrix det map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3032-L3036
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3032-L3036

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_det_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (r : ℕ) (ts : Fin r → R) (u : R)
    (T : Matrix (Fin r) (Fin r) R) (b : Fin r → R) :
    f (Formalism.CountingSumsFrames.borderedMatrix r ts u T b).det =
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => f (ts i)) (f u) (T.map f) (fun l => f (b l))).det := by sorry
