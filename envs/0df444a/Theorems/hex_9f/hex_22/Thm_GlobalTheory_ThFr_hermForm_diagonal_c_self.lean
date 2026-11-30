-- Prove2me | Theorems.hex_9f.hex_22.Thm_GlobalTheory_ThFr_hermForm_diagonal_c_self
-- name    : GlobalTheory.ThFr.hermForm_diagonal_c_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:48:59.020586+00:00
-- url     : https://prove2.me/theorems/9f224cbf-5d40-5f36-9dae-9594bd45e0cd
-- title:
--   Th Fr: herm Form diagonal c self
-- statement:
--   The Th Fr construction uses the herm Form diagonal c self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/DifferentiableOnDetHMat.lean#L279-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/DifferentiableOnDetHMat.lean#L279-L291

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.ThFr.hermForm_diagonal_c_self {x : Frame X.Ψ r} (hx : x ∈ X.dom) (ho : X.IsOrtho x)
    (v : Fin r → E) :
    hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ)) (per X x v ∘ idx) (per X x v ∘ idx) =
      ((∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v) : ℝ) : ℂ) := by sorry
