-- Prove2me | Theorems.hex_af.hex_72.Thm_GlobalTheory_Cyc_ExpScalar_expStar_mul_sub
-- name    : GlobalTheory.Cyc.ExpScalar.expStar_mul_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:28:02.044065+00:00
-- url     : https://prove2.me/theorems/af72541e-e60e-501e-9a9e-7f24e11bb576
-- title:
--   Exp Scalar: exp Star mul sub
-- statement:
--   The Exp Scalar construction uses the exp Star mul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExpStarZeroNear.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExpStarZeroNear.lean#L18-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_df.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValuedStatement
import Definitions.hex_42.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevelStatement
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLatticeStatement
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpScalar
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.ExpScalar.expStar_mul_sub (LT : LocTheory) (G : Subgroup (GQ l)) (e : ℕ) (c : ℚ_[l])
    {z z' : GQ l → ℚ_[l]} {α α' : Om l} (h : ExpStar LT G e z α) (h' : ExpStar LT G e z' α') :
    ExpStar LT G e (fun σ => c * z σ - z' σ) (algebraMap ℚ_[l] (Om l) c * α - α') := by sorry
