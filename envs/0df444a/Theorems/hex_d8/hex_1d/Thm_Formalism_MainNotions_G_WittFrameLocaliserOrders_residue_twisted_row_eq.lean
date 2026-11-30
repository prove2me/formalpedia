-- Prove2me | Theorems.hex_d8.hex_1d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_twisted_row_eq
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_twisted_row_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:53.379867+00:00
-- url     : https://prove2.me/theorems/d81db6a3-1329-57d2-9e21-c7ec6e2b0687
-- title:
--   Witt Frame Localiser Orders: residue twisted row eq
-- statement:
--   The Witt Frame Localiser Orders construction uses the residue twisted row eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3669-L3696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3669-L3696

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_twisted_row_eq [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (r : ℕ)
    (g' g : Matrix (Fin k) (Fin k) (WF p n')) (hn : Even n') (a : ℤ) (ha : ¬ Even a) (b : Fin k)
    (ι : GaloisField p n' →+* FF O)
    (hι : ∀ x, ι (WittVector.constantCoeff x) = IsLocalRing.residue O (algebraMap (WF p n') O x))
    (m t : ℕ) (hm : m = (a % (n' : ℤ)).toNat + n' * t) :
    MvPolynomial.map (IsLocalRing.residue O) (dualRowIntegral S.w r g' g a b) =
      ∑ b' : Fin k, (if b'.val < r then 0 else X (posOf n' a, b')) *
        (C (ι (WittVector.constantCoeff ((g⁻¹ * g') b b')))) ^ p ^ m := by sorry
