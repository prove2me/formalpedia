-- Prove2me | Theorems.hex_94.hex_1e.Thm_GlobalTheory_isAffineHom_diagonal_of_isSeparated
-- name    : GlobalTheory.isAffineHom_diagonal_of_isSeparated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:30:28.548609+00:00
-- url     : https://prove2.me/theorems/941e9028-20f6-5f25-8b0f-c17cc66d32b2
-- title:
--   Global Theory: is Affine Hom diagonal of is Separated
-- statement:
--   The Global Theory construction uses the is Affine Hom diagonal of is Separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L32-L37

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}

theorem GlobalTheory.isAffineHom_diagonal_of_isSeparated {S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [IsSeparated f] : IsAffineHom (pullback.diagonal (terminal.from X)) := by sorry
