-- Prove2me | Theorems.hex_61.hex_a1.Thm_UpperTheory_V_Ws_H5_lam_twD
-- name    : UpperTheory.V.Ws.H5.lam_twD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:05:06.74264+00:00
-- url     : https://prove2.me/theorems/61a1e3a4-ec99-5783-ad82-1c343ecdd4ca
-- title:
--   H5: lam tw D
-- statement:
--   The H5 construction uses the lam tw D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L53-L55

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.H5
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]

theorem UpperTheory.V.Ws.H5.lam_twD (D : GDet n A G) (γ : G →* Aˣ) (i : ℕ) (y : MonoidAlgebra A G) :
    (twD D γ).lam i y = D.lam i (twA γ A y) := by sorry
