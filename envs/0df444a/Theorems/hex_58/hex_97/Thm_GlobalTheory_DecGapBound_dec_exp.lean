-- Prove2me | Theorems.hex_58.hex_97.Thm_GlobalTheory_DecGapBound_dec_exp
-- name    : GlobalTheory.DecGapBound.dec_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:53.26713+00:00
-- url     : https://prove2.me/theorems/58973b6e-df4a-5a3d-b685-a2c8885db76d
-- title:
--   Dec Gap Bound: dec exp
-- statement:
--   The Dec Gap Bound construction uses the dec exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DecGapOfFormula.lean#L159-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DecGapOfFormula.lean#L159-L216

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound

theorem GlobalTheory.DecGapBound.dec_exp (hF : FormulaGap) (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hlam : IsHCParam lam) (hDS : IsDS ε lam σ)
    (h : ℝ) (hgap : GapAtLeast ε lam h)
    (hh : 120 * (n : ℝ) * ((rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : inP ε X) (u : H) (hu : u ∈ lowKSub ε lam σ)
    (v : H) (hv : v ∈ lowKSub ε lam σ) :
    ‖⟪v, σ (NormedSpace.exp X) u⟫_ℂ‖ ≤ decHS h (rkR ε) (Real.sqrt (hs X)) * ‖u‖ * ‖v‖ := by sorry
