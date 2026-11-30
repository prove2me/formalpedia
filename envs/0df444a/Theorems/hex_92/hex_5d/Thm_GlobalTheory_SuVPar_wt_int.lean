-- Prove2me | Theorems.hex_92.hex_5d.Thm_GlobalTheory_SuVPar_wt_int
-- name    : GlobalTheory.SuVPar.wt_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:11:50.569552+00:00
-- url     : https://prove2.me/theorems/925dec58-cad0-55af-bc24-5c3b09005241
-- title:
--   Su VPar: wt int
-- statement:
--   The Su VPar construction uses the wt int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L61-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L61-L126

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_8b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SuVPar
open GlobalTheory.DSSU

theorem GlobalTheory.SuVPar.wt_int {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hE : Ext ε m π' π)
    (Λ : Fin n → ℝ) (hΛ : ∑ a, Λ a = 0) (v : H) (hv : v ≠ 0) (hw : IsWtS π' Λ v) (a : Fin n) :
    ∃ k : ℤ, Λ a + (m : ℝ) / n = k := by sorry
