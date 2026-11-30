-- Prove2me | Theorems.hex_b2.hex_e7.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_conj_mem_closure
-- name    : GlobalTheory.CompanionTheory.PlaneSA.MemConj.conj_mem_closure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:05:09.545179+00:00
-- url     : https://prove2.me/theorems/b2e79dc8-09bd-5402-96d0-c4ce1a7e4e53
-- title:
--   Mem Conj: conj mem closure
-- statement:
--   The Mem Conj construction uses the conj mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L59-L68

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.MemConj.conj_mem_closure (s : Pl F) {δ δ' : Q d β F} (h1 : δ * δ' = 1) (h2 : δ' * δ = 1)
    {x : Q d β (AF F)} (hx : x ∈ closure (SAQ d β s)) :
    (rat δ : Q d β (AF F)) * x * rat δ' ∈ closure (SAQ d β s) := by sorry
