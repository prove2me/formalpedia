-- Prove2me | Theorems.hex_56.hex_cc.Thm_GroundTheory_ProfCoh_tensorLiftOfAlgHom_tensorEquiv
-- name    : GroundTheory.ProfCoh.tensorLiftOfAlgHom_tensorEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:27.702894+00:00
-- url     : https://prove2.me/theorems/56cc5077-bd1f-5d4c-8e51-3275b7e02495
-- title:
--   Prof Coh: tensor Lift Of Alg Hom tensor Equiv
-- statement:
--   The Prof Coh construction uses the tensor Lift Of Alg Hom tensor Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L28-L31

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

theorem GroundTheory.ProfCoh.tensorLiftOfAlgHom_tensorEquiv (t : v.adicCompletion F ⊗[F] L) :
    tensorLiftOfAlgHom j (tensorEquiv L v t) = Algebra.TensorProduct.lift (Algebra.ofId _ _) j
      (fun _ _ ↦ Commute.all _ _) t := by sorry
