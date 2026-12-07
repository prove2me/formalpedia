-- Prove2me | Theorems.hex_d3.hex_a9.Thm_GlobalTheory_FormHtLower_gaussAbs_coeff_along_le
-- name    : GlobalTheory.FormHtLower.gaussAbs_coeff_along_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:59:25.50923+00:00
-- url     : https://prove2.me/theorems/d3a91abd-a6f9-569f-be17-2c5cd4ffd8b3
-- title:
--   Form Ht Lower: gauss Abs coeff along le
-- statement:
--   The Form Ht Lower construction uses the gauss Abs coeff along le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L257-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L257-L267

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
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

theorem GlobalTheory.FormHtLower.gaussAbs_coeff_along_le {K ι : Type} [Field K] [NumberField K] (v : FinitePlace K) {d : ι → K}
    (hd : ∀ p, v (d p) ≤ 1) (f : MvPolynomial ι K) (j : ℕ) : gaussAbs v ((along d f).coeff j) ≤ gaussAbs v f := by sorry
