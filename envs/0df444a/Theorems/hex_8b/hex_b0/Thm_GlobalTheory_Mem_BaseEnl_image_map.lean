-- Prove2me | Theorems.hex_8b.hex_b0.Thm_GlobalTheory_Mem_BaseEnl_image_map
-- name    : GlobalTheory.Mem.BaseEnl.image_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:58:21.893481+00:00
-- url     : https://prove2.me/theorems/8bb0c853-52cc-5782-9010-47af776df7d0
-- title:
--   Base Enl: image map
-- statement:
--   The Base Enl construction uses the image map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToMapSurj.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToMapSurj.lean#L25-L36

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseEnl
open GlobalTheory.Mem.BaseExt
variable {L L' : Type} [Field L] [Field L'] [CharZero L] [CharZero L'] (ι : L →ₐ[ℚ] L')
  (K : IntermediateField ℚ L)

theorem GlobalTheory.Mem.BaseEnl.image_map {E : Type} [Field E] (𝔞 : Ideal (𝓞 E)) (e : E → L) :
    extend (toMap ι K) (Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : L) = e (a : E)}) =
      Submodule.span (𝓞 (K.map ι)) {x : K.map ι | ∃ a ∈ 𝔞, (x : L') = ι (e (a : E))} := by sorry
