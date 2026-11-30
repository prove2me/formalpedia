-- Prove2me | Theorems.hex_d2.hex_b9.Thm_GroundTheory_Global_det_conjugates_ne_zero
-- name    : GroundTheory.Global.det_conjugates_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:05.236171+00:00
-- url     : https://prove2.me/theorems/d2b95118-87f2-5289-8628-ff0a22a3bef0
-- title:
--   Global: det conjugates ne zero
-- statement:
--   The Global construction uses the det conjugates ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean#L17-L45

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
omit [NumberField K] [NumberField L] [NumberField M]

theorem GroundTheory.Global.det_conjugates_ne_zero [DecidableEq ι] (τ : ι → (M ≃ₐ[K] M))
    (hτ : Function.Injective fun i ↦ (τ i : M →ₐ[K] M).comp (IsScalarTower.toAlgHom K L M))
    (b : Module.Basis ι K L) :
    (Matrix.of fun i j ↦ τ i (algebraMap L M (b j))).det ≠ 0 := by sorry
