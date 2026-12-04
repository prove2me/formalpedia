-- Prove2me | Theorems.hex_a9.hex_a0.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_Low_homology_nerveCx
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.Low.homology_nerveCx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:59:54.255499+00:00
-- url     : https://prove2.me/theorems/a9a09e75-9bb4-5d30-a073-39d7acbc76f6
-- title:
--   Low: homology nerve Cx
-- statement:
--   The Low construction uses the homology nerve Cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainCohomologyNerveHomologyEquiv.lean#L64-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainCohomologyNerveHomologyEquiv.lean#L64-L87

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_5d.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainCohomologyNerveHomologyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.Low
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.Low.homology_nerveCx :
    ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R),
    Nonempty (LinearMap.ker (MainStatements.Hodge.dn F 0) ≃ₗ[R] (nerveCx.obj (toMod F)).homology 0) ∧
      ∀ n, Nonempty (MainStatements.Hodge.Hs F n ≃ₗ[R] (nerveCx.obj (toMod F)).homology (n + 1)) := by sorry
