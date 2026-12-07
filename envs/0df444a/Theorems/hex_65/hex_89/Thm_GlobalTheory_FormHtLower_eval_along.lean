-- Prove2me | Theorems.hex_65.hex_89.Thm_GlobalTheory_FormHtLower_eval_along
-- name    : GlobalTheory.FormHtLower.eval_along
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:59:05.366677+00:00
-- url     : https://prove2.me/theorems/65897cd3-43a8-5a3e-94ba-f04e3596ab0d
-- title:
--   Form Ht Lower: eval along
-- statement:
--   The Form Ht Lower construction uses the eval along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L172-L180

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {R : Type} [CommRing R] {ι : Type}

theorem GlobalTheory.FormHtLower.eval_along {S : Type} [CommRing S] (φ : R →+* S) (d : ι → R) (z : ι → S) (t : S) (f : MvPolynomial ι R) :
    ((along d f).map (eval₂Hom φ z)).eval t = eval₂Hom φ (fun p => z p + t * φ (d p)) f := by sorry
