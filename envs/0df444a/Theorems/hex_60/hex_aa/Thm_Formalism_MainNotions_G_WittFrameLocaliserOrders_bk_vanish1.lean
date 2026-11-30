-- Prove2me | Theorems.hex_60.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_vanish1
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_vanish1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:56.874671+00:00
-- url     : https://prove2.me/theorems/60aa5d88-3c1f-53e0-9c3a-58f3bebb088c
-- title:
--   Witt Frame Localiser Orders: bk vanish1
-- statement:
--   The Witt Frame Localiser Orders construction uses the bk vanish1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3800-L3852
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3800-L3852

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_vanish1 (S : UniformizedDVR p O) (hrk : r ≤ k) (hn : Even n') (g : Matrix (Fin k) (Fin k) (WF p n'))
    {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g') (aZ : Fin (r + 1) → ℤ)
    (hev : ∀ l, Even (aZ l)) (An : Fin (r + 1) → ℕ)
    (hAn : ∀ l, ∃ t : ℕ, An l = (aZ l % (n' : ℤ)).toNat + n' * t) (Sn : ℕ) (hle : ∀ l, An l ≤ Sn)
    (cols : Fin (r + 1) → Fin k) :
    InWj S.w (subst p n' O S.w n' r g'
      (Matrix.of fun l c' : Fin (r + 1) => xg p n' O n' g (aZ l) (cols c') ^ p ^ (Sn - An l)).det) 1 := by sorry
