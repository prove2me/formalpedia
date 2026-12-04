-- Prove2me | Theorems.hex_80.hex_fd.Thm_GlobalTheory_FieldSize_image_toComap
-- name    : GlobalTheory.FieldSize.image_toComap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:58:58.952574+00:00
-- url     : https://prove2.me/theorems/80fd3eab-1b16-5f18-971b-1c9f2c1b55b8
-- title:
--   Field Size: image to Comap
-- statement:
--   The Field Size construction uses the image to Comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBaseOfRich.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBaseOfRich.lean#L17-L29

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.BaseExt
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.image_toComap {E : Type} [Field E] (F K : IntermediateField ℚ ℂ) (h : F ≤ K) (𝔞 : Ideal (𝓞 E))
    (c : E → ℂ) (e : E → K) (he : ∀ a, (e a : ℂ) = c a) :
    extend (toComap F K h) (Submodule.span (𝓞 F) {x : F | ∃ a ∈ 𝔞, (x : ℂ) = c (a : E)}) =
      Submodule.span (𝓞 (F.comap K.val : IntermediateField ℚ K))
        {x : (F.comap K.val : IntermediateField ℚ K) | ∃ a ∈ 𝔞, (x : K) = e (a : E)} := by sorry
