-- Prove2me | Theorems.hex_58.hex_8f.Thm_UpperTheory_V_Fr_frame_extension_of_locallyConstant
-- name    : UpperTheory.V.Fr.frame_extension_of_locallyConstant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:13.000227+00:00
-- url     : https://prove2.me/theorems/588f2a93-c0d5-5a85-8cf8-2e881cc00209
-- title:
--   Fr: frame extension of locally Constant
-- statement:
--   The Fr construction uses the frame extension of locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameExtensionOfLocallyConstant.lean#L11-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameExtensionOfLocallyConstant.lean#L11-L89

import Definitions.hex_25.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrYMap
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_9b.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrameExtensionOfLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.frame_extension_of_locallyConstant :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] {F : Frame l k} {C₀ : ℕ}, F.Ok C₀ → ∀ a ∈ F.strS k, ∃ x ∈ Z1C F.loc (chRep (F.Ψ⁻¹ ^ 2 * F.delK k)) (fun _ => ⊥), x.1 F.c = 0 ∧ ∀ g : F.G0, a g = x.1 g * F.Ψ g := by sorry
