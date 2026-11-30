-- Prove2me | Theorems.hex_86.hex_ef.Thm_GroundTheory_Automorphic_Anisotropic_norm_aeval_le_one
-- name    : GroundTheory.Automorphic.Anisotropic.norm_aeval_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:46:18.496503+00:00
-- url     : https://prove2.me/theorems/86ef7d8e-fddf-57db-a378-ce4122b4594b
-- title:
--   Anisotropic: norm aeval le one
-- statement:
--   The Anisotropic construction uses the norm aeval le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L58-L66

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {F : Type*} [NormedField F] {N m d : ℕ}
variable {K : Type*} [Field K] [Algebra K F]

theorem GroundTheory.Automorphic.Anisotropic.norm_aeval_le_one [IsUltrametricDist F] (p : MvPolynomial (Fin N) K)
    (hp : ∀ s ∈ p.support, ‖algebraMap K F (p.coeff s)‖ ≤ 1) (y : Fin N → F) (hy : ‖y‖ ≤ 1) :
    ‖MvPolynomial.aeval y p‖ ≤ 1 := by sorry
