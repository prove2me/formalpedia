-- Prove2me | Theorems.hex_4a.hex_6f.Thm_GroundTheory_Automorphic_Anisotropic_baseMap_ofId_eq_includeRight
-- name    : GroundTheory.Automorphic.Anisotropic.baseMap_ofId_eq_includeRight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:28.357971+00:00
-- url     : https://prove2.me/theorems/4a6fb15a-e63c-53b4-99e2-c8422322b6cf
-- title:
--   Anisotropic: base Map of Id eq include Right
-- statement:
--   The Anisotropic construction uses the base Map of Id eq include Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivisionCompact.lean#L41-L51

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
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
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}

theorem GroundTheory.Automorphic.Anisotropic.baseMap_ofId_eq_includeRight (ξ : K ⊗[K] D) :
    baseMap (Algebra.ofId K 𝔸[K]) ξ =
      Algebra.TensorProduct.includeRight (Algebra.TensorProduct.lid K D ξ) := by sorry
