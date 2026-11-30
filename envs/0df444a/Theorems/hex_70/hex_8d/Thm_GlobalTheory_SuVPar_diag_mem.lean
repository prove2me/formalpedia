-- Prove2me | Theorems.hex_70.hex_8d.Thm_GlobalTheory_SuVPar_diag_mem
-- name    : GlobalTheory.SuVPar.diag_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:36.518317+00:00
-- url     : https://prove2.me/theorems/708dd421-9aa4-5bb9-a1cd-1ab915d2df56
-- title:
--   Su VPar: diag mem
-- statement:
--   The Su VPar construction uses the diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscent.lean#L9-L27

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

theorem GlobalTheory.SuVPar.diag_mem {n : ℕ} (ε : Fin n → Bool) (θ : Fin n → ℝ) (hθ : ∑ a, θ a = 0) :
    Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈ SUset ε := by sorry
