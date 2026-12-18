-- Prove2me | Theorems.hex_65.hex_48.Thm_GlobalTheory_PairTerm_whole_ext
-- name    : GlobalTheory.PairTerm.whole_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:15:20.127564+00:00
-- url     : https://prove2.me/theorems/6548cb8b-dffa-5f8a-b2f0-c8e8bc2f6ef1
-- title:
--   Pair Term: whole ext
-- statement:
--   The Pair Term construction uses the whole ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L187-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L187-L231

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_ShFam_Descent_Rep_map
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_ShFam_Descent_Val_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
variable {D : D7} {p : ℕ} [Fact p.Prime] {N : ℕ} {L A Cp ι : Type} [Fintype Cp] [Fintype ι]

theorem GlobalTheory.PairTerm.whole_ext {rk : ι → Emb D p → ℕ} (M : ∀ la, DV.Mdl D p N (rk la))
    (rt' : ∀ la, Bool × Rt D.what₂.Tau N → (M la).Z.LB) (num : Cp → Multiset A → ℝ) (sym : Bool × L → A) (d : ℕ)
    (rt : Rt D.what₂.Tau N → L) (wl : Fin (D.R.f * N) ⊕ Fin (D.R.f * N) → L)
    (cl : ∀ la, Bool × L → (M la).Z.Ch) (Dv : ∀ la, L → (M la).Z.VDiv) (lg : ℝ) (w : ι → ℝ)
    (h : ∀ (l : L) (ν : Fin d → Bool × L), ∑ c, (num c (sym (false, l) ::ₘ Finset.univ.val.map fun i => sym (ν i)) -
      num c (sym (true, l) ::ₘ Finset.univ.val.map fun i => sym (ν i))) =
      lg * ∑ la, w la * ((((M la).Z.capDeg (Dv la l) (∏ i, cl la (ν i)) : ℚ) : ℝ) / ((M la).cov : ℝ)))
    (hrt : ∀ la b x, cl la (b, rt x) = (M la).Z.c1 (rt' la (b, x)))
    (hl : ∀ la i, cl la (false, wl (.inl i)) = (M la).Z.c1 ((M la).lieW.x i) ∧
      cl la (true, wl (.inl i)) = (M la).Z.c1 ((M la).lieW.x' i) ∧ Dv la (wl (.inl i)) = (M la).lieW.Dv i)
    (ho : ∀ la i, cl la (false, wl (.inr i)) = (M la).Z.c1 ((M la).omW.x i) ∧
      cl la (true, wl (.inr i)) = (M la).Z.c1 ((M la).omW.x' i) ∧ Dv la (wl (.inr i)) = (M la).omW.Dv i)
    (k m : ℕ) (hk : 1 ≤ k) (hm : m + k = d + 1) (G : MvPolynomial (Vm D.what₂.Tau N) ℚ)
    (hG : G.IsWeightedHomogeneous (wt D.what₂.Tau N) m) :
    ∑ c, numL (num c) (d + 1) (rename sym (toR (evL rt wl ((X (Sum.inr (false, k)) - X (Sum.inr (true, k))) * G)))) =
      lg * ∑ la, w la * ((chk (M la).lieW k (evC (M la) (rt' la) G) + chk (M la).omW k (evC (M la) (rt' la) G)) /
        ((M la).cov : ℝ)) := by sorry
