-- Prove2me | Theorems.hex_4d.hex_b7.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_mk
-- name    : GlobalTheory.CompanionTheory.KTypeCone.hwSp_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:50.314296+00:00
-- url     : https://prove2.me/theorems/4db70b35-437a-586c-baef-191a8db83248
-- title:
--   KType Cone: hw Sp mk
-- statement:
--   The KType Cone construction uses the hw Sp mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L186-L193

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

theorem GlobalTheory.CompanionTheory.KTypeCone.hwSp_mk {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    {ν : Fin n → ℝ} {x : V} {w : W} (hx : x ∈ hwSp E1 E2 ν) (hw : w ∈ hwSp F1 F2 ν) :
    (WithLp.toLp 2 (x, w) : 𝐘) ∈ hwSp (sumF E1 F1) (sumF E2 F2) ν := by sorry
