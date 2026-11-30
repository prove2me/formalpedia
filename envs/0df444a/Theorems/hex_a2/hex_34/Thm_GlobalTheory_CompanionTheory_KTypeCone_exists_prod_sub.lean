-- Prove2me | Theorems.hex_a2.hex_34.Thm_GlobalTheory_CompanionTheory_KTypeCone_exists_prod_sub
-- name    : GlobalTheory.CompanionTheory.KTypeCone.exists_prod_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:50.836263+00:00
-- url     : https://prove2.me/theorems/a2341934-380e-5805-bf23-71ca07d193cb
-- title:
--   KType Cone: exists prod sub
-- statement:
--   The KType Cone construction uses the exists prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L202-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L202-L208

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

theorem GlobalTheory.CompanionTheory.KTypeCone.exists_prod_sub (S1 : Submodule ℂ V) (S2 : Submodule ℂ W) [FiniteDimensional ℂ S1] [FiniteDimensional ℂ S2] :
    ∃ S : Submodule ℂ 𝐘, FiniteDimensional ℂ S ∧ ∀ y : 𝐘, y ∈ S ↔ y.ofLp.1 ∈ S1 ∧ y.ofLp.2 ∈ S2 := by sorry
