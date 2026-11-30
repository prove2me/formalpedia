-- Prove2me | Theorems.hex_5f.hex_9f.Thm_GlobalTheory_CompanionTheory_KTypeCone_adj_two
-- name    : GlobalTheory.CompanionTheory.KTypeCone.adj_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:11.185789+00:00
-- url     : https://prove2.me/theorems/5f9fe066-97d0-4777-8d17-847d9f432da1
-- title:
--   KType Cone: adj two
-- statement:
--   The KType Cone construction uses the adj two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L310-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L310-L315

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

theorem GlobalTheory.CompanionTheory.KTypeCone.adj_two (hp : IsPair E1 E2) (a b : Fin n) (x y : V) : ⟪E2 a b x, y⟫_ℂ = ⟪x, E1 b a y⟫_ℂ := by sorry
