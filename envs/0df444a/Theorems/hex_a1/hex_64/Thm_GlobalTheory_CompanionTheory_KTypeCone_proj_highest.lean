-- Prove2me | Theorems.hex_a1.hex_64.Thm_GlobalTheory_CompanionTheory_KTypeCone_proj_highest
-- name    : GlobalTheory.CompanionTheory.KTypeCone.proj_highest
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:46.986031+00:00
-- url     : https://prove2.me/theorems/a1646983-0657-52c4-8f3a-b533b10c3469
-- title:
--   KType Cone: proj highest
-- statement:
--   The KType Cone construction uses the proj highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L29-L51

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

theorem GlobalTheory.CompanionTheory.KTypeCone.proj_highest {Kf : Fin n → Fin n → Module.End ℂ Y}
    (hK : ∀ a b (x y : Y), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) {S : Submodule ℂ Y}
    (hS : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) {μ : Fin n → ℝ} {z p r : Y}
    (hz : KHighest (fun _ => true) Kf μ z) (hp : p ∈ S) (hr : r ∈ Sᗮ) (e : z = p + r) :
    KHighest (fun _ => true) Kf μ p := by sorry
