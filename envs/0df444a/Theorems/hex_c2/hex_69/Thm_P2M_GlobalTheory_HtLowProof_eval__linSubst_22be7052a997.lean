-- Prove2me | Theorems.hex_c2.hex_69.Thm_P2M_GlobalTheory_HtLowProof_eval__linSubst_22be7052a997
-- name    : P2M_GlobalTheory_HtLowProof_eval__linSubst_22be7052a997
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:00:54.421483+00:00
-- url     : https://prove2.me/theorems/c269aec5-9c53-54e2-a86d-187438fc70be
-- title:
--   P2 M Global Theory Ht Low Proof eval  lin Subst 22be7052a997: P2 M Global Theory Ht Low Proof eval  lin Subst 22be7052a997
-- statement:
--   The P2 M Global Theory Ht Low Proof eval  lin Subst 22be7052a997 construction uses the P2 M Global Theory Ht Low Proof eval  lin Subst 22be7052a997 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiformHeightLowerBound.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiformHeightLowerBound.lean#L95-L105

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLeOfBounded
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegreeStatement
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBound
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory GlobalTheory.HtLowProof

theorem P2M_GlobalTheory_HtLowProof_eval__linSubst_22be7052a997 {F : Type} [Field F] {B N n : ℕ} (s : F →+* ℂ) (w : Matrix (Fin N) (Fin n) F)
    (G : MvPolynomial (Fin B × Fin N) F) (z : Fin B × Fin n → ℂ) :
    eval₂ s z (linSubst w G) = eval (fun q => ∑ k, z (q.1, k) * s (w q.2 k)) (MvPolynomial.map s G) := by sorry

alias «GlobalTheory».«HtLowProof».«eval₂_linSubst» := P2M_GlobalTheory_HtLowProof_eval__linSubst_22be7052a997
