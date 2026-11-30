-- Prove2me | Theorems.hex_a0.hex_24.Thm_GlobalTheory_Amp_GramVol_vol_le
-- name    : GlobalTheory.Amp.GramVol.vol_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:01.101057+00:00
-- url     : https://prove2.me/theorems/a0248042-5ff1-5265-af90-e29e484eab7e
-- title:
--   Gram Vol: vol le
-- statement:
--   The Gram Vol construction uses the vol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulVec.lean#L100-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulVec.lean#L100-L162

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_3e.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MeasurePreservingPiCompProd
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.GramVol

theorem GlobalTheory.Amp.GramVol.vol_le (d c j : ℕ) (hj : j ≤ d) (g : Matrix (Fin (d + c)) (Fin (d + c)) ℂ) (hg : ‖g.det‖ = 1)
    (P : Submodule ℂ (EuclideanSpace ℂ (Fin (d + c)))) (hP : d ≤ Module.finrank ℂ P) (R t : ℝ) (hR : 0 < R)
    (ht : 0 ≤ t) :
    volume {B : Fin j → Fin (d + c) → ℂ | (∀ b, eucl (g *ᵥ B b) ≤ R) ∧ gramProj P (fun b => g *ᵥ B b) ≤ t} ≤
      ENNReal.ofReal ((t ^ (2 * (d - j)) * R ^ (2 * j ^ 2) * Real.pi ^ (j * d) / ((d - j).factorial : ℝ) ^ j) *
        (Real.pi * R ^ 2) ^ (c * j)) := by sorry
