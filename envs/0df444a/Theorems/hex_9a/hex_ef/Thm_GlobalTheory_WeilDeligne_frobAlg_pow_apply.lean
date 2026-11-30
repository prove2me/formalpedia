-- Prove2me | Theorems.hex_9a.hex_ef.Thm_GlobalTheory_WeilDeligne_frobAlg_pow_apply
-- name    : GlobalTheory.WeilDeligne.frobAlg_pow_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:05:11.532717+00:00
-- url     : https://prove2.me/theorems/9aef41af-e88f-4c27-9736-319c33d1ab13
-- title:
--   Weil Deligne: frob Alg pow apply
-- statement:
--   The Weil Deligne construction uses the frob Alg pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionElementFrobeniusPower.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionElementFrobeniusPower.lean#L9-L16

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_0d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionElementFrobeniusPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.frobAlg_pow_apply (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (m : ℕ) (a : L) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) a = a ^ (Fintype.card K ^ m) := by sorry
