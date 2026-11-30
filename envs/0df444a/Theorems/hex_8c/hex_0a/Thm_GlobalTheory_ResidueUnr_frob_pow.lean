-- Prove2me | Theorems.hex_8c.hex_0a.Thm_GlobalTheory_ResidueUnr_frob_pow
-- name    : GlobalTheory.ResidueUnr.frob_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:07.916937+00:00
-- url     : https://prove2.me/theorems/8c0a8819-0ff0-496e-a7aa-ec302a3871f1
-- title:
--   Residue Unr: frob pow
-- statement:
--   The Residue Unr construction uses the frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnramifiedNearIntegralComplexPadic.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnramifiedNearIntegralComplexPadic.lean#L110-L118

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_b2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnramifiedNearIntegralComplexPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.ResidueUnr
open Polynomial
local notation "PX" => (Polynomial.X)
local notation "PC" => (Polynomial.C)
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.ResidueUnr.frob_pow (a : ℕ) : ∀ z : PadicAlgCl l, ‖z‖ ≤ 1 → ‖z ^ (l ^ a) - 1‖ < 1 → ‖z - 1‖ < 1 := by sorry
