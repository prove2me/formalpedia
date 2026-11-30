-- Prove2me | Theorems.hex_cc.hex_2e.Thm_GroundTheory_Automorphic_Anisotropic_baseMap_ofId_injective
-- name    : GroundTheory.Automorphic.Anisotropic.baseMap_ofId_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:27.342233+00:00
-- url     : https://prove2.me/theorems/cc2e6255-3d1d-5f68-90b1-93a64df24f0f
-- title:
--   Anisotropic: base Map of Id injective
-- statement:
--   The Anisotropic construction uses the base Map of Id injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L113-L121

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable [NumberField K]
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))

theorem GroundTheory.Automorphic.Anisotropic.baseMap_ofId_injective :
    Function.Injective (baseMap (Algebra.ofId K 𝔸[K]) : K ⊗[K] E → 𝔸[K] ⊗[K] E) := by sorry
