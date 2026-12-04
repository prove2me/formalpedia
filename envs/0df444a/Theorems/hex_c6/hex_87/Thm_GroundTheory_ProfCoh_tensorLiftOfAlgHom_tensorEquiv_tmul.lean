-- Prove2me | Theorems.hex_c6.hex_87.Thm_GroundTheory_ProfCoh_tensorLiftOfAlgHom_tensorEquiv_tmul
-- name    : GroundTheory.ProfCoh.tensorLiftOfAlgHom_tensorEquiv_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:30.768485+00:00
-- url     : https://prove2.me/theorems/c6877469-be65-5d72-a589-8e53a5e78a8e
-- title:
--   Prof Coh: tensor Lift Of Alg Hom tensor Equiv tmul
-- statement:
--   The Prof Coh construction uses the tensor Lift Of Alg Hom tensor Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L33-L37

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

theorem GroundTheory.ProfCoh.tensorLiftOfAlgHom_tensorEquiv_tmul (a : v.adicCompletion F) (x : L) :
    tensorLiftOfAlgHom j (tensorEquiv L v (a ⊗ₜ x)) =
      algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) a * j x := by sorry
