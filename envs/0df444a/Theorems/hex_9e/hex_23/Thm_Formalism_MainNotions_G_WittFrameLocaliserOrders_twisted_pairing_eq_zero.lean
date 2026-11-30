-- Prove2me | Theorems.hex_9e.hex_23.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twisted_pairing_eq_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.twisted_pairing_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:27.632448+00:00
-- url     : https://prove2.me/theorems/9e238c7e-4773-5778-9017-000992fe702c
-- title:
--   Witt Frame Localiser Orders: twisted pairing eq zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the twisted pairing eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3619-L3653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3619-L3653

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.twisted_pairing_eq_zero {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] {r k : ℕ} (hrk : r ≤ k)
    (x : Fin r → R) (y : Fin k → R) (α β : Fin k → Fin k → R) (m e : ℕ)
    (hαβ : ∀ i b', ∑ c, α i c * β c b' = if i = b' then 1 else 0) (hy : ∀ b' : Fin k, b'.val < r → y b' = 0) :
    ∑ c, (∑ i : Fin r, x i * α (Fin.castLE hrk i) c ^ p ^ m) ^ p ^ e * ∑ b', y b' * β c b' ^ p ^ (m + e) = 0 := by sorry
