-- Prove2me | Theorems.hex_61.hex_95.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_tor_chr_apply
-- name    : UpperTheory.V.UnitaryThreeInertia.TorStep.tor_chr_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:07.900291+00:00
-- url     : https://prove2.me/theorems/61950860-6acc-5f22-a0c9-6daa8e39a3e7
-- title:
--   Tor Step: tor chr apply
-- statement:
--   The Tor Step construction uses the tor chr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L162-L169

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep

theorem UpperTheory.V.UnitaryThreeInertia.TorStep.tor_chr_apply {O D : Type} [CommRing O] [Group D] (Ψ : D →* Oˣ) (A : Type) [CommRing A] [Algebra O A]
    (g : D) : (tor A (chr Ψ A g)).val = diagonal fun a => algebraMap O A (psi Ψ a g) := by sorry
