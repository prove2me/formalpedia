-- Prove2me | Theorems.hex_78.hex_26.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_fst
-- name    : GlobalTheory.CompanionTheory.KTypeCone.hwSp_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:43.678613+00:00
-- url     : https://prove2.me/theorems/7826085e-ea2c-5c2a-a97b-acad09f3910f
-- title:
--   KType Cone: hw Sp fst
-- statement:
--   The KType Cone construction uses the hw Sp fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L166-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L166-L174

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

theorem GlobalTheory.CompanionTheory.KTypeCone.hwSp_fst {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    {ν : Fin n → ℝ} {y : 𝐘} (h : y ∈ hwSp (sumF E1 F1) (sumF E2 F2) ν) : y.ofLp.1 ∈ hwSp E1 E2 ν := by sorry
