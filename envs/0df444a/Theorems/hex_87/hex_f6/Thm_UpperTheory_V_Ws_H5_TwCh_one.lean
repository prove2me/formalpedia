-- Prove2me | Theorems.hex_87.hex_f6.Thm_UpperTheory_V_Ws_H5_TwCh_one
-- name    : UpperTheory.V.Ws.H5.TwCh.one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:52.567321+00:00
-- url     : https://prove2.me/theorems/87f6e047-a49c-5c13-b6b2-765641d533db
-- title:
--   Tw Ch: one
-- statement:
--   The Tw Ch construction uses the one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L80-L86

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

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
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Ws.H5.TwCh.one (F : GFrame l) (R : Type) [CommRing R] [IsLocalRing R] : TwCh F (1 : F.G₀ →* Rˣ) := by sorry
