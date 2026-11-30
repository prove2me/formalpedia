-- Prove2me | Theorems.hex_65.hex_12.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gen_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gen_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:21.75159+00:00
-- url     : https://prove2.me/theorems/65122b2d-06b2-5812-954a-3c818b9f3c29
-- title:
--   Witt Frame Localiser Orders: bc gen mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc gen mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4209-L4230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4209-L4230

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {w Fr Q g}
variable (Fr)
variable {Fr}
variable (w Fr Q g)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gen_mul (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) : ∀ (i j : ℕ × (ℕ → ℕ)) (E E' : ℕ)
    (a b : MvPolynomial (TV n' k) (KK O)), a ∈ bc_gen w Fr Q g Dl i E → b ∈ bc_gen w Fr Q g Dl j E' →
    a * b ∈ bc_gen w Fr Q g Dl (i + j) (E + E') := by sorry
