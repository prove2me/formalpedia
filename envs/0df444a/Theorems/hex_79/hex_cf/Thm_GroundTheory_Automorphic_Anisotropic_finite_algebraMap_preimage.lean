-- Prove2me | Theorems.hex_79.hex_cf.Thm_GroundTheory_Automorphic_Anisotropic_finite_algebraMap_preimage
-- name    : GroundTheory.Automorphic.Anisotropic.finite_algebraMap_preimage
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:42:50.288899+00:00
-- url     : https://prove2.me/theorems/79cf106d-addf-5271-85fc-cebe9ffe5a4d
-- title:
--   Anisotropic: finite algebra Map preimage
-- statement:
--   The Anisotropic construction uses the finite algebra Map preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L58-L70

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Anisotropic.finite_algebraMap_preimage {X : Set 𝔸[K]} (hX : IsCompact X) :
    (algebraMap K 𝔸[K] ⁻¹' X).Finite := by sorry
