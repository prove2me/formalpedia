-- Prove2me | Theorems.hex_8f.hex_9f.Thm_GroundTheory_Global_ideleClassMap_ideleClassNorm_eq_prod
-- name    : GroundTheory.Global.ideleClassMap_ideleClassNorm_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:45:19.098132+00:00
-- url     : https://prove2.me/theorems/8f9f5c30-3d46-52e8-97d6-eb0e30397416
-- title:
--   Global: idele Class Map idele Class Norm eq prod
-- statement:
--   The Global construction uses the idele Class Map idele Class Norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L91-L97

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  {ι : Type*} [Fintype ι]

theorem GroundTheory.Global.ideleClassMap_ideleClassNorm_eq_prod (τ : ι → (M ≃ₐ[K] M))
    (hτ : Function.Injective fun i ↦ (τ i : M →ₐ[K] M).comp (IsScalarTower.toAlgHom K L M))
    (hcard : Fintype.card ι = Module.finrank K L) (c : IdeleClassGroup L) :
    ideleClassMap K M (ideleClassNorm K L c) = ∏ i, τ i • ideleClassMap L M c := by sorry
