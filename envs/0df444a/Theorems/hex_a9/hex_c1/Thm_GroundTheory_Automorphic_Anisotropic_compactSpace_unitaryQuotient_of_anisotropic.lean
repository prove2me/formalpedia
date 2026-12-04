-- Prove2me | Theorems.hex_a9.hex_c1.Thm_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic
-- name    : GroundTheory.Automorphic.Anisotropic.compactSpace_unitaryQuotient_of_anisotropic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:24.946382+00:00
-- url     : https://prove2.me/theorems/a9c185c6-e375-578a-82f8-ce8073223eed
-- title:
--   Anisotropic: compact Space unitary Quotient of anisotropic
-- statement:
--   The Anisotropic construction uses the compact Space unitary Quotient of anisotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Anisotropic.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Anisotropic.lean#L49-L52

import Mathlib
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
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
variable [NumberField K]

theorem GroundTheory.Automorphic.Anisotropic.compactSpace_unitaryQuotient_of_anisotropic (hH : IsUnit H.det)
    (haniso : ∀ x : ι → E, (fun i => conj K E (x i)) ⬝ᵥ (H *ᵥ x) = 0 → x = 0) :
    CompactSpace (RightCosetSpace (unitaryDiagonal K H).range) := by sorry
