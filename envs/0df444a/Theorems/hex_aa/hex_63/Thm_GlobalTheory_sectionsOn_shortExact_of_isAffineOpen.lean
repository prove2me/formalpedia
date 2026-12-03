-- Prove2me | Theorems.hex_aa.hex_63.Thm_GlobalTheory_sectionsOn_shortExact_of_isAffineOpen
-- name    : GlobalTheory.sectionsOn.shortExact_of_isAffineOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:36.087304+00:00
-- url     : https://prove2.me/theorems/aa63c155-73d7-54a0-9a2f-668763d97f2b
-- title:
--   sections On: short Exact of is Affine Open
-- statement:
--   The sections On construction uses the short Exact of is Affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L116-L122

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
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]

theorem GlobalTheory.sectionsOn.shortExact_of_isAffineOpen {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (sectionsOn.map R S.f U) ∧
      Function.Exact (sectionsOn.map R S.f U) (sectionsOn.map R S.g U) ∧
      Function.Surjective (sectionsOn.map R S.g U) := by sorry
