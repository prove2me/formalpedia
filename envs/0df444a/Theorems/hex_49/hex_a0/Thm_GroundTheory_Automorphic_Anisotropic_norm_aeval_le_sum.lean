-- Prove2me | Theorems.hex_49.hex_a0.Thm_GroundTheory_Automorphic_Anisotropic_norm_aeval_le_sum
-- name    : GroundTheory.Automorphic.Anisotropic.norm_aeval_le_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:08.864723+00:00
-- url     : https://prove2.me/theorems/49a09c62-3d47-5bf7-9978-904d795c6bdb
-- title:
--   Anisotropic: norm aeval le sum
-- statement:
--   The Anisotropic construction uses the norm aeval le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicHeight.lean#L47-L56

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

theorem GroundTheory.Automorphic.Anisotropic.norm_aeval_le_sum (p : MvPolynomial (Fin N) K) (y : Fin N → F) (hy : ‖y‖ ≤ 1) :
    ‖MvPolynomial.aeval y p‖ ≤ ∑ s ∈ p.support, ‖algebraMap K F (p.coeff s)‖ := by sorry
