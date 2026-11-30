-- Prove2me | Theorems.hex_d5.hex_4c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_congr
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:49.435875+00:00
-- url     : https://prove2.me/theorems/d54cf358-505f-5968-8fd5-3a02843cff57
-- title:
--   Witt Frame Localiser Orders: key Matrix congr
-- statement:
--   The Witt Frame Localiser Orders construction uses the key Matrix congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3205-L3208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3205-L3208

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_congr {R : Type} [CommRing R] {r : ℕ} {ts ts' : Fin r → R} {u u' : R}
    {T T' : Matrix (Fin r) (Fin r) R} {b b' : Fin r → R} (h1 : ts = ts') (h2 : u = u') (h3 : T = T') (h4 : b = b') :
    Formalism.CountingSumsFrames.borderedMatrix r ts u T b = Formalism.CountingSumsFrames.borderedMatrix r ts' u' T' b' := by sorry
