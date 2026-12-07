-- Prove2me | Theorems.hex_d6.hex_cf.Thm_GlobalTheory_FormHtLower_homog_coeff_along
-- name    : GlobalTheory.FormHtLower.homog_coeff_along
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:51.803851+00:00
-- url     : https://prove2.me/theorems/d6cf63a9-a6d1-5690-a17e-cb63f4c3cb94
-- title:
--   Form Ht Lower: homog coeff along
-- statement:
--   The Form Ht Lower construction uses the homog coeff along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L218-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L218-L255

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory GlobalTheory.ChowHt
open GlobalTheory GlobalTheory.FormHtLower

theorem GlobalTheory.FormHtLower.homog_coeff_along {K : Type} [Field K] {B N : ℕ} (b : Fin B) (u : Fin N → K) {a : Fin B → ℕ}
    {f : MvPolynomial (Fin B × Fin N) K} (hf : IsMultiHomogeneous a f) (j : ℕ)
    (h0 : (along (inBlock b u) f).coeff j ≠ 0) :
    ∃ a' : Fin B → ℕ, IsMultiHomogeneous a' ((along (inBlock b u) f).coeff j) ∧ ∑ i, a' i + j = ∑ i, a i := by sorry
