-- Prove2me | Theorems.hex_c3.hex_01.Thm_GroundTheory_Automorphic_Anisotropic_map_baseMap_mul
-- name    : GroundTheory.Automorphic.Anisotropic.map_baseMap_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:46:12.592376+00:00
-- url     : https://prove2.me/theorems/c3019d2e-6e39-514f-b1ae-081369c0dde8
-- title:
--   Anisotropic: map base Map mul
-- statement:
--   The Anisotropic construction uses the map base Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L83-L85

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
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']

theorem GroundTheory.Automorphic.Anisotropic.map_baseMap_mul (f : R →ₐ[K] R') (X Y : Matrix ι ι (R ⊗[K] E)) :
    (X * Y).map (baseMap f) = X.map (baseMap f) * Y.map (baseMap f) := by sorry
