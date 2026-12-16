-- Prove2me | Theorems.hex_d7.hex_9c.Thm_GlobalTheory_ChartQ_stepQ_of_reindex
-- name    : GlobalTheory.ChartQ.stepQ_of_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:19.81336+00:00
-- url     : https://prove2.me/theorems/d79c402e-710b-5811-bf8a-5c2740de7c6f
-- title:
--   Chart Q: step Q of reindex
-- statement:
--   The Chart Q construction uses the step Q of reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepQOfReindex.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepQOfReindex.lean#L17-L52

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_65.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianClassConditionOfChartClasses
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLatticeStatement
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_Mem_Col2_Crd_Ortho_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChartQ
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem GlobalTheory.ChartQ.stepQ_of_reindex (hc : CMData F E) (S : HSpace E) {n : ℕ} (h : S.rank = n) {σ : E →ₐ[F] E}
    (hσ : σ = hc.sig) {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ a b, J a b = S.gram (Fin.cast h.symm a) (Fin.cast h.symm b))
    {gp : Fin 2 → ℕ} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (K : Formalism.L2.Forms.StepLevel F E σ J T f bad) (H0 : Formalism.L2.Herm.StepLevel hc S gp T f)
    (hQ : ∀ v ∈ Q, ((T : ℕ) : 𝓞 F) ∉ v.asIdeal ∧ ∀ j, ((gp j : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (hLb : K.Lb = reL h H0.Lb) (hU : ∀ v, v ∉ Q → K.Uloc v = (H0.Uloc v).map (reGL h _).toMonoidHom) :
    ∃ L : Formalism.L2.Herm.StepLevelQ hc S gp T f Q, L.Lb = H0.Lb ∧
      (∀ v, K.Uloc v = (L.Uloc v).map (reGL h _).toMonoidHom) ∧ K.U = L.U.map (reGL h _).toMonoidHom := by sorry
