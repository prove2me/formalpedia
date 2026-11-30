-- Prove2me | Theorems.hex_57.hex_a8.Thm_GlobalTheory_Oscillator_inner_unitOp
-- name    : GlobalTheory.Oscillator.inner_unitOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:34.544918+00:00
-- url     : https://prove2.me/theorems/57a869ec-f6e5-5479-aeeb-e8b0ee4c9030
-- title:
--   Oscillator: inner unit Op
-- statement:
--   The Oscillator construction uses the inner unit Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L201-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean#L201-L209

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open GlobalTheory.Oscillator
variable {P Q : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : OscPol P Q →ₗ[ℂ] H}

theorem GlobalTheory.Oscillator.inner_unitOp (h : IsFockIP ι) (a b : Ix P Q) (f g : OscPol P Q) :
    inner ℂ (ι (unitOp a b f)) (ι g) = (sgn a : ℂ) * (sgn b : ℂ) * inner ℂ (ι f) (ι (unitOp b a g)) := by sorry
