-- Prove2me | Theorems.hex_be.hex_00.Thm_GroundTheory_ProfCoh_placeOfAlgHom_comp
-- name    : GroundTheory.ProfCoh.placeOfAlgHom_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:08.347719+00:00
-- url     : https://prove2.me/theorems/be0083d7-396f-5bca-a6ec-0dcd6fd1dce2
-- title:
--   Prof Coh: place Of Alg Hom comp
-- statement:
--   The Prof Coh construction uses the place Of Alg Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L164-L170

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))

theorem GroundTheory.ProfCoh.placeOfAlgHom_comp (g : Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F)) :
    placeOfAlgHom (((g : AlgebraicClosure (v.adicCompletion F) →ₐ[v.adicCompletion F]
      AlgebraicClosure (v.adicCompletion F)).restrictScalars F).comp j) = placeOfAlgHom j := by sorry
