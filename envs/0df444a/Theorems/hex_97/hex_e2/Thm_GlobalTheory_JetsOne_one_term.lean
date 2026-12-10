-- Prove2me | Theorems.hex_97.hex_e2.Thm_GlobalTheory_JetsOne_one_term
-- name    : GlobalTheory.JetsOne.one_term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:12:48.466123+00:00
-- url     : https://prove2.me/theorems/97e2aaaf-272a-5857-b8b5-a6e68ab8576a
-- title:
--   Jets One: one term
-- statement:
--   The Jets One construction uses the one term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L166-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGlue.lean#L166-L205

import Mathlib
import Definitions.hex_55.hex_03.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsChain
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7}
variable {V V' : ℕ → HSp D} {Mo Mo' : ℕ → Type} [∀ n, AddCommGroup (Mo n)] [∀ n, Module ℂ (Mo n)]
  [∀ n, AddCommGroup (Mo' n)] [∀ n, Module ℂ (Mo' n)]
variable {comp : ∀ n, GfC (V n) → GfC (V (n + 1)) → Mo n →ₗ[ℂ] Mo (n + 1)} {v : GfC (V 0) → Mo 0}
  {comp' : ∀ n, GfC (V' n) → GfC (V' (n + 1)) → Mo' n →ₗ[ℂ] Mo' (n + 1)} {v' : GfC (V' 0) → Mo' 0}
  {ρ : ∀ n, GA D (V n) →* Module.End ℂ (Mo n)} {ker : ∀ n, GA D (V n) → GA D (V (n + 1)) → ℂ} {Λ : ∀ n, Module.Dual ℂ (Mo n)}
  {ρ' : ∀ n, GA D (V' n) →* Module.End ℂ (Mo' n)} {ker' : ∀ n, GA D (V' n) → GA D (V' (n + 1)) → ℂ}
  {Λ' : ∀ n, Module.Dual ℂ (Mo' n)} {N : ℕ} {s : GA D (V' N) →* GA D (V N)} {e : GfC (V' N) → GfC (V N)}
  {B : Mo N →ₗ[ℂ] Mo' N →ₗ[ℂ] ℂ}
  (hc : ∀ n < N, ArrowOK comp ρ ker Λ n) {F : GA D (V 0) → ℂ} (hF : IsFinReal (ρ 0) F (Λ 0) v)
  (hFa : ∀ γ ∈ GQ (V 0), ∀ g, F (γ * g) = F g)
  (hc' : ∀ n < N, ArrowOK comp' ρ' ker' Λ' n) {F' : GA D (V' 0) → ℂ} (hF' : IsFinReal (ρ' 0) F' (Λ' 0) v')
  (hFa' : ∀ γ ∈ GQ (V' 0), ∀ g, F' (γ * g) = F' g)
  (h : LastOK (ρ N) (Λ N) (ρ' N) (Λ' N) s e B)
include hc hF hFa hc' hF' hFa' h

theorem GlobalTheory.JetsOne.one_term (μ : ∀ n, Measure (GA D (V n))) (fd : ∀ n, Set (GA D (V n)))
    (K : ∀ n, Subgroup (GL (Fin (V n).rank) (Lev.EAf D)))
    (hK : ∀ n < N, IsOpenCompactLevel _ (K n) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K n ≤ K₀ ∧ IsMeasDef _ K₀ (μ n) (fd n)) ∧
      ∀ k ∈ Lev.levA _ (K n), FixAt ker F n k ∧ ∀ g h, ker n (g * k) h = ker n g h)
    (μ' : ∀ n, Measure (GA D (V' n))) (fd' : ∀ n, Set (GA D (V' n)))
    (K' : ∀ n, Subgroup (GL (Fin (V' n).rank) (Lev.EAf D)))
    (hK' : ∀ n < N, IsOpenCompactLevel _ (K' n) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K' n ≤ K₀ ∧ IsMeasDef _ K₀ (μ' n) (fd' n)) ∧
      ∀ k ∈ Lev.levA _ (K' n), FixAt ker' F' n k ∧ ∀ g h, ker' n (g * k) h = ker' n g h)
    (hN : IsOpenCompactLevel _ (K' N) ∧ (∃ K₀, IsOpenCompactLevel _ K₀ ∧ K' N ≤ K₀ ∧ IsMeasDef _ K₀ (μ' N) (fd' N)) ∧
      ∀ k ∈ Lev.levA _ (K' N), FixAt ker F N (s k) ∧ FixAt ker' F' N k) :
    ∫ g in fd' N, liftC μ fd ker F N (s g) * liftC μ' fd' ker' F' N g ∂μ' N =
      ∑ᶠ c : (∀ j : Fin N, FinCl (V j) (K j)) × (∀ i : Fin (N + 1), FinCl (V' i) (K' i)),
        ((∏ j : Fin N, wgt (V j) (μ j) (K j) (c.1 j)) * ∏ i : Fin (N + 1), wgt (V' i) (μ' i) (K' i) (c.2 i)) *
          pairP comp v comp' v' N B (ptX N e (fun j => Quotient.out (c.1 j)) (fun i => Quotient.out (c.2 i)))
            (ext (P := fun j => GfC (V' j)) (N + 1) fun i => Quotient.out (c.2 i)) := by sorry
