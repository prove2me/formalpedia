-- Prove2me | Theorems.hex_d1.hex_b9.Thm_GlobalTheory_TorusElementPower_torusElt_pow_eq
-- name    : GlobalTheory.TorusElementPower.torusElt_pow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:35.586727+00:00
-- url     : https://prove2.me/theorems/d1b9e87e-ede6-59b6-a0bd-aed520e996b3
-- title:
--   Torus Element Power: torus Elt pow eq
-- statement:
--   The Torus Element Power construction uses the torus Elt pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeedOrbKVanish.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeedOrbKVanish.lean#L13-L19

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_6f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwahoriRegularSplit
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCompactCharacterVanishing
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeedOrbKVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TorusElementPower

theorem GlobalTheory.TorusElementPower.torusElt_pow_eq {k : Type} [Field k] {N : ℕ} (ϖ : kˣ) (ν : Fin N → ℤ) (m : ℕ) :
    GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν ^ m = GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun a => (m : ℤ) * ν a) := by sorry
