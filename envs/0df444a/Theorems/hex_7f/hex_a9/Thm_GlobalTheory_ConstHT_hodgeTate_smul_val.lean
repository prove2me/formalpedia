-- Prove2me | Theorems.hex_7f.hex_a9.Thm_GlobalTheory_ConstHT_hodgeTate_smul_val
-- name    : GlobalTheory.ConstHT.hodgeTate_smul_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:00.83988+00:00
-- url     : https://prove2.me/theorems/7fa94e5b-27b4-5bba-b692-75dc7674cad6
-- title:
--   Const HT: hodge Tate smul val
-- statement:
--   The Const HT construction uses the hodge Tate smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L64-L81

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT

theorem GlobalTheory.ConstHT.hodgeTate_smul_val {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (G : PDivGroup p O)
    (a : ℤ_[p]) (t : G.Tate) (n : ℕ) :
    (hodgeTate G (a • t)).1 n = (digit n a : O) • (hodgeTate G t).1 n := by sorry
