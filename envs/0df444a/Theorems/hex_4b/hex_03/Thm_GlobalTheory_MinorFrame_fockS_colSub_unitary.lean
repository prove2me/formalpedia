-- Prove2me | Theorems.hex_4b.hex_03.Thm_GlobalTheory_MinorFrame_fockS_colSub_unitary
-- name    : GlobalTheory.MinorFrame.fockS_colSub_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:03.211153+00:00
-- url     : https://prove2.me/theorems/4b0331da-ed5d-58a3-9bf6-b7476f07963f
-- title:
--   Minor Frame: fock S col Sub unitary
-- statement:
--   The Minor Frame construction uses the fock S col Sub unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSFockColumnSubstitutionUnitary.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSFockColumnSubstitutionUnitary.lean#L54-L64

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.MinorFrame.fockS_colSub_unitary : ∀ {ι : Type} [Fintype ι] (a d : ℕ) (u : ι → Matrix.unitaryGroup (Fin a) ℂ)
    (P Q : GlobalTheory.MinorFrame.Pol ι d a),
    Formalism.L2.DIV.fockS (GlobalTheory.MinorFrame.colSub (fun τ => (u τ : Matrix (Fin a) (Fin a) ℂ)) P)
      (GlobalTheory.MinorFrame.colSub (fun τ => (u τ : Matrix (Fin a) (Fin a) ℂ)) Q) = Formalism.L2.DIV.fockS P Q := by sorry
