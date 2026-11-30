-- Prove2me | Theorems.hex_6d.hex_76.Thm_GlobalTheory_CompanionTheory_KTypeCone_exists_adj
-- name    : GlobalTheory.CompanionTheory.KTypeCone.exists_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:51.087073+00:00
-- url     : https://prove2.me/theorems/6d765dbb-c827-5778-9927-882cef0322b1
-- title:
--   KType Cone: exists adj
-- statement:
--   The KType Cone construction uses the exists adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L317-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L317-L339

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}

theorem GlobalTheory.CompanionTheory.KTypeCone.exists_adj (hp : IsPair E1 E2) {p : Module.End ℂ V × Module.End ℂ W} (hpA : p ∈ pairAlg E1 E2 F1 F2) :
    ∃ q ∈ pairAlg E1 E2 F1 F2, ∀ x y : V, ⟪p.1 x, y⟫_ℂ = ⟪x, q.1 y⟫_ℂ := by sorry
