-- Prove2me | Theorems.hex_af.hex_09.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjStep_conj_mem_suppAt
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ConjStep.conj_mem_suppAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:27.042651+00:00
-- url     : https://prove2.me/theorems/af095bc2-6efb-596e-b01a-102b1a690e59
-- title:
--   Conj Step: conj mem supp At
-- statement:
--   The Conj Step construction uses the conj mem supp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjClosure.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjClosure.lean#L15-L21

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximationStatement
import Definitions.hex_80.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFiniteStatement
import Definitions.hex_be.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjStep
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.ConjStep.conj_mem_suppAt {T : Set (Pl F)} (c : (Q d β (AF F))ˣ) {g : Q d β (AF F)}
    (hg : g ∈ SuppAt d β T) :
    ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * g * (c : Q d β (AF F)) ∈ SuppAt d β T := by sorry
