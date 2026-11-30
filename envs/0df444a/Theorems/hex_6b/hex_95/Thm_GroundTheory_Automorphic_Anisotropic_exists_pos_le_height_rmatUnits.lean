-- Prove2me | Theorems.hex_6b.hex_95.Thm_GroundTheory_Automorphic_Anisotropic_exists_pos_le_height_rmatUnits
-- name    : GroundTheory.Automorphic.Anisotropic.exists_pos_le_height_rmatUnits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:56.080131+00:00
-- url     : https://prove2.me/theorems/6b95b276-09e9-5332-b348-cc24e923e5a8
-- title:
--   Anisotropic: exists pos le height rmat Units
-- statement:
--   The Anisotropic construction uses the exists pos le height rmat Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L131-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L131-L162

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)

theorem GroundTheory.Automorphic.Anisotropic.exists_pos_le_height_rmatUnits :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ normOneUnits b, ∀ ξv : Fin d → K, ξv ≠ 0 →
      ε ≤ Reduction.height (rmatUnits b 𝔸[K] x) ξv := by sorry
