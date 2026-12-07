-- Prove2me | Theorems.hex_49.hex_b9.Thm_GlobalTheory_LatSelfDualAll_smul_mem_latAtV
-- name    : GlobalTheory.LatSelfDualAll.smul_mem_latAtV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:10:23.433279+00:00
-- url     : https://prove2.me/theorems/49b9d745-a2e7-5cdc-a0e5-80125858a653
-- title:
--   Lat Self Dual All: smul mem lat At V
-- statement:
--   The Lat Self Dual All construction uses the smul mem lat At V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergLatticeSelfDualEveryFinitePlace.lean#L125-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergLatticeSelfDualEveryFinitePlace.lean#L125-L144

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_StdDual_one_le_codiff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Idele WithZero
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.StdDual (codiff codiff_ne_zero one_le_codiff)
noncomputable section
open GlobalTheory GlobalTheory.LatSelfDualAll
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatSelfDualAll.smul_mem_latAtV (σ : E →ₐ[F] E) (B : Base F E) {n d r s r' s' : ℕ} {X : Spc F E n} {W : Spc F E d}
    (hstd : IsStd B.ψ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (v : Pl F) {t : AF F} (ht : At (evFin F v) t)
    (hψ : ∀ y ∈ v.adicCompletionIntegers F, psiLoc B.ψ v (evFin F v t * y) = 1) {x : Fin n → E} (hx : x ∈ X.L)
    {y : Fin d → E} (hy : y ∈ W.L) (hyd : ∀ x' ∈ W.L, form σ W.J y x' ∈ (algebraMap (𝓞 E) E).range) :
    t • incM F (Matrix.vecMulVec x y) ∈ latAtV X W v := by sorry
