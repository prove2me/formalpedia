-- Prove2me | Theorems.hex_72.hex_c4.Thm_GlobalTheory_NormalDescent_charpoly_reverse_coeff_smul
-- name    : GlobalTheory.NormalDescent.charpoly_reverse_coeff_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T18:36:23.965575+00:00
-- url     : https://prove2.me/theorems/72c4f004-64e9-474d-80fe-758144bd99c7
-- title:
--   Normal Descent: charpoly reverse coeff smul
-- statement:
--   The Normal Descent construction uses the charpoly reverse coeff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReversedCharpolyCoeffInDomainMul.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReversedCharpolyCoeffInDomainMul.lean#L10-L22

import Mathlib
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_ca.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReversedCharpolyCoeffInDomainMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Polynomial TensorProduct
open GlobalTheory GlobalTheory.NormalDescent

theorem GlobalTheory.NormalDescent.charpoly_reverse_coeff_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (c : K) (k : ℕ) :
    (c • f).charpoly.reverse.coeff k = c ^ k * f.charpoly.reverse.coeff k := by sorry
