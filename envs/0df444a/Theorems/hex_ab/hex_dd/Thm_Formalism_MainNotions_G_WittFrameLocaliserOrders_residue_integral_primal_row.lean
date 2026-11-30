-- Prove2me | Theorems.hex_ab.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_integral_primal_row
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_integral_primal_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:11:22.88259+00:00
-- url     : https://prove2.me/theorems/abdd57c8-13d3-4771-b7af-69347f012cee
-- title:
--   Witt Frame Localiser Orders: residue integral primal row
-- statement:
--   The Witt Frame Localiser Orders construction uses the residue integral primal row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L508-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L508-L531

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_integral_primal_row [IsDiscreteValuationRing O] (S : UniformizedDVR p O) {r : ℕ} (hrk : r ≤ k)
    (h : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) (b : Fin k) (ι : GaloisField p n' →+* FF O)
    (hι : ∀ x, ι (WittVector.constantCoeff x) = IsLocalRing.residue O (algebraMap (WF p n') O x))
    (m t : ℕ) (hm : m = (a % (n' : ℤ)).toNat + n' * t) :
    MvPolynomial.map (IsLocalRing.residue O) (integralPrimalRow p n' O S.w r h a b) =
      ∑ i : Fin r, X (posOf n' a, Fin.castLE hrk i) *
        (C (ι (WittVector.constantCoeff (h (Fin.castLE hrk i) b)))) ^ p ^ m := by sorry
