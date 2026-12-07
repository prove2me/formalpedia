-- Prove2me | Theorems.hex_ab.hex_7a.Thm_GlobalTheory_FormHtLower_eval_linSubst_map
-- name    : GlobalTheory.FormHtLower.eval_linSubst_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:59:20.641616+00:00
-- url     : https://prove2.me/theorems/ab7aedc2-1643-56c8-9aa6-0bc94cb2dbdd
-- title:
--   Form Ht Lower: eval lin Subst map
-- statement:
--   The Form Ht Lower construction uses the eval lin Subst map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L299-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L299-L308

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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

theorem GlobalTheory.FormHtLower.eval_linSubst_map {K : Type} [Field K] {B N : ℕ} (σ : K →+* ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (g : MvPolynomial (Fin B × Fin N) K) (z : Fin B × Fin N → ℂ) :
    eval z (linSubst A (MvPolynomial.map σ g)) = eval₂Hom σ (fun q => A.mulVec (fun i => z (q.1, i)) q.2) g := by sorry
