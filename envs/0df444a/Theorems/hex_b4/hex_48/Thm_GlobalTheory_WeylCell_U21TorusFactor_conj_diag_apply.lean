-- Prove2me | Theorems.hex_b4.hex_48.Thm_GlobalTheory_WeylCell_U21TorusFactor_conj_diag_apply
-- name    : GlobalTheory.WeylCell.U21TorusFactor.conj_diag_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:53.672029+00:00
-- url     : https://prove2.me/theorems/b448be0a-689a-537f-8fef-c483ca315c39
-- title:
--   U21 Torus Factor: conj diag apply
-- statement:
--   The U21 Torus Factor construction uses the conj diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRankOneSphericalIntegrandDiagonalTorusFac.lean#L21-L43

import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_87.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRankOneSphericalIntegrandDiagonalTorusFac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21TorusFactor
open Formalism.UG

theorem GlobalTheory.WeylCell.U21TorusFactor.conj_diag_apply {R : Type} [CommRing R] {n : ℕ} (s : Equiv.Perm (Fin n))
    (Y Yi T : Matrix (Fin n) (Fin n) R) (hinv : Yi * Y = 1)
    (hY : ∀ i j, i ≠ s j → Y i j = 0) (hYi : ∀ i j, j ≠ s i → Yi i j = 0)
    (hT : ∀ i j, i ≠ j → T i j = 0) (i j : Fin n) :
    (Yi * T * Y) i j = if i = j then T (s i) (s i) else 0 := by sorry
