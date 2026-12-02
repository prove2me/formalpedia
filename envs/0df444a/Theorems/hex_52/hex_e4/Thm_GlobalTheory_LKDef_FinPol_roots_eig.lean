-- Prove2me | Theorems.hex_52.hex_e4.Thm_GlobalTheory_LKDef_FinPol_roots_eig
-- name    : GlobalTheory.LKDef.FinPol.roots_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:26:01.216676+00:00
-- url     : https://prove2.me/theorems/52e4cbe6-61d7-59ed-a017-a88dce683e59
-- title:
--   Fin Pol: roots eig
-- statement:
--   The Fin Pol construction uses the roots eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L101-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L101-L173

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpairEigenRootNormSq
import Definitions.hex_bb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinpolyDefinitePairsTermNeZero
import Theorems.hex_3d.hex_c3.Thm_GlobalTheory_LKMid_roots_eig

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

theorem GlobalTheory.LKDef.FinPol.roots_eig (G : HTGroup p) (P : DPair G) (v : InfinitePlace G.F) (w : ℂ)
    (hw : P.pol.eval₂ v.embedding w = 0) : ∃ x : Fin G.n → ℂ, x ≠ 0 ∧ G.psi v P.γ *ᵥ x = w • x := by sorry
