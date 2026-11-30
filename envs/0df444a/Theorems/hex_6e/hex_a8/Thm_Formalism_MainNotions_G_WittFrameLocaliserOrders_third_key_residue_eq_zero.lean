-- Prove2me | Theorems.hex_6e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_third_key_residue_eq_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.third_key_residue_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:56:37.018379+00:00
-- url     : https://prove2.me/theorems/6ea83d45-f3c1-5d50-9712-b2990832ee48
-- title:
--   Witt Frame Localiser Orders: third key residue eq zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the third key residue eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3698-L3737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3698-L3737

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.third_key_residue_eq_zero [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (Fr : Frames n' r) (hrk : r ≤ k)
    {g g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g') (hn : Even n') (s : ℤ)
    (hs : ¬ Even s) (hA : RowsEvenTopsBefore Fr s) (l : Fin r) :
    MvPolynomial.map (IsLocalRing.residue O)
      (∑ c : Fin k, integralPrimalRow p n' O S.w r (g'⁻¹ * g) (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val *
        dualRowIntegral S.w r g' g s c) = 0 := by sorry
