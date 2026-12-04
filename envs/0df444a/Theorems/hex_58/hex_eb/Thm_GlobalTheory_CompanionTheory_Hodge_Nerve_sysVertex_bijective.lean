-- Prove2me | Theorems.hex_58.hex_eb.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_sysVertex_bijective
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.sysVertex_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:59:10.591619+00:00
-- url     : https://prove2.me/theorems/58eb3c37-218f-5655-a894-a10b1ad7a541
-- title:
--   Nerve: sys Vertex bijective
-- statement:
--   The Nerve construction uses the sys Vertex bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechStructureSheafComparison.lean#L128-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechStructureSheafComparison.lean#L128-L136

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f6.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechStructureSheafComparison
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R)) [Algebra R Γ(X, ⊤)]
  {P : Type} [SemilatticeInf P] (S : MainStatements.Hodge.Sys X P) {κ : Type} (e : κ → P)
variable (hs : ∀ r : R, algebraMap R Γ(X, ⊤) r = s.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.sysVertex_bijective (t : Finset κ) (ht : t.Nonempty) : Function.Bijective (sysVertex s S e hs t) := by sorry
