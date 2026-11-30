-- Prove2me | Theorems.hex_8c.hex_5c.Thm_GlobalTheory_HermitianSignatureForms_sim_eq
-- name    : GlobalTheory.HermitianSignatureForms.sim_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:24.809217+00:00
-- url     : https://prove2.me/theorems/8c5c0b35-2cc9-5332-93e6-defa8e0724c6
-- title:
--   Hermitian Signature Forms: sim eq
-- statement:
--   The Hermitian Signature Forms construction uses the sim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L292-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L292-L301

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HermitianSignatureForms.sim_eq (G : HTGroup p) (w : InfinitePlace G.F) (β : G.Cˣ) (y : grp G β) :
    (G.psi w (y.1.1 : G.C))ᴴ * herm G w β * G.psi w (y.1.1 : G.C) = ((((y.1.2 : ℚ) : ℝ)) : ℂ) • herm G w β := by sorry
