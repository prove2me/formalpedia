-- Prove2me | Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_KTypeCone_kF_sumF
-- name    : GlobalTheory.CompanionTheory.KTypeCone.kF_sumF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:49.641137+00:00
-- url     : https://prove2.me/theorems/5c22818c-c1c2-55b0-84fe-cbad11565ac8
-- title:
--   KType Cone: k F sum F
-- statement:
--   The KType Cone construction uses the k F sum F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L133-L137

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

theorem GlobalTheory.CompanionTheory.KTypeCone.kF_sumF (E1 E2 : Fin n → Fin n → Module.End ℂ V) (F1 F2 : Fin n → Fin n → Module.End ℂ W) (a b : Fin n) :
    kF (sumF E1 F1) (sumF E2 F2) a b = dsum (kF E1 E2 a b, kF F1 F2 a b) := by sorry
