-- Prove2me | Theorems.hex_cd.hex_ed.Thm_GlobalTheory_SuVPar_rho_diff
-- name    : GlobalTheory.SuVPar.rho_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:12:07.31181+00:00
-- url     : https://prove2.me/theorems/cdedf18d-7c16-5e1e-bcbe-2d5a943862a7
-- title:
--   Su VPar: rho diff
-- statement:
--   The Su VPar construction uses the rho diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L33-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L33-L59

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

theorem GlobalTheory.SuVPar.rho_diff {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (hinj : Function.Injective lam) (a : Fin n) :
    ∃ k : ℤ, rhoNh ε lam a - rhoCh ε lam a = ((n : ℝ) - 1) / 2 - k := by sorry
