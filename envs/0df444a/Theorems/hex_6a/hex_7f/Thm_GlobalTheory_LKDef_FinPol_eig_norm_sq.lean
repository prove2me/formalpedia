-- Prove2me | Theorems.hex_6a.hex_7f.Thm_GlobalTheory_LKDef_FinPol_eig_norm_sq
-- name    : GlobalTheory.LKDef.FinPol.eig_norm_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:25:25.06476+00:00
-- url     : https://prove2.me/theorems/6a7f9cc2-4073-5e61-9d1e-6c9c8c20b633
-- title:
--   Fin Pol: eig norm sq
-- statement:
--   The Fin Pol construction uses the eig norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L175-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L175-L198

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpairEigenRootNormSq
import Definitions.hex_bb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinpolyDefinitePairsTermNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.FinPol
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKDef.FinPol.eig_norm_sq (G : HTGroup p) (P : DPair G) (v : InfinitePlace G.F) (w : ℂ) (x : Fin G.n → ℂ)
    (hx0 : x ≠ 0) (hx : G.psi v P.γ *ᵥ x = w • x) : ‖w‖ ^ 2 = ((P.c : ℚ) : ℝ) := by sorry
