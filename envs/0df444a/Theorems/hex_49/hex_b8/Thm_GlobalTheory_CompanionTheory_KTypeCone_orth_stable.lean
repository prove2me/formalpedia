-- Prove2me | Theorems.hex_49.hex_b8.Thm_GlobalTheory_CompanionTheory_KTypeCone_orth_stable
-- name    : GlobalTheory.CompanionTheory.KTypeCone.orth_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:47.599353+00:00
-- url     : https://prove2.me/theorems/49b82f35-0541-5153-af87-3d884985e6f8
-- title:
--   KType Cone: orth stable
-- statement:
--   The KType Cone construction uses the orth stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L18-L24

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
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem GlobalTheory.CompanionTheory.KTypeCone.orth_stable {Kf : Fin n → Fin n → Module.End ℂ Y}
    (hK : ∀ a b (x y : Y), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) {S : Submodule ℂ Y}
    (hS : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (a b : Fin n) {r : Y} (hr : r ∈ Sᗮ) : Kf a b r ∈ Sᗮ := by sorry
