-- Prove2me | Theorems.hex_d5.hex_f8.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_continuous_star_q
-- name    : GlobalTheory.CompanionTheory.PlaneSA.MemConj.continuous_star_q
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:05:15.825755+00:00
-- url     : https://prove2.me/theorems/d5f8a7f7-36ce-53e5-a7cb-16d8e1fcc94c
-- title:
--   Mem Conj: continuous star q
-- statement:
--   The Mem Conj construction uses the continuous star q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L123-L132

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

theorem GlobalTheory.CompanionTheory.PlaneSA.MemConj.continuous_star_q {K : Type} [CommRing K] [Algebra F K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (star : Q d β K → Q d β K) := by sorry
