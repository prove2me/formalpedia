-- Prove2me | Theorems.hex_c1.hex_e2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_alg_hom_minor_matrix_det
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.alg_hom_minor_matrix_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:58.326284+00:00
-- url     : https://prove2.me/theorems/c1e2f891-dafd-5175-ab35-4f769375a816
-- title:
--   Witt Frame Localiser Orders: alg hom minor matrix det
-- statement:
--   The Witt Frame Localiser Orders construction uses the alg hom minor matrix det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3210-L3214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3210-L3214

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.alg_hom_minor_matrix_det {K R R' : Type} [CommRing K] [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (f : R →ₐ[K] R') (r : ℕ) (ts : Fin r → R) (u : R) (T : Matrix (Fin r) (Fin r) R) (b : Fin r → R) :
    f (Formalism.CountingSumsFrames.borderedMatrix r ts u T b).det =
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => f (ts i)) (f u) (T.map f) (fun l => f (b l))).det := by sorry
