-- Prove2me | Theorems.hex_76.hex_c9.Thm_GlobalTheory_LocM_StepBasis_exists_basis
-- name    : GlobalTheory.LocM.StepBasis.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:48:01.710104+00:00
-- url     : https://prove2.me/theorems/76c95417-138a-534c-b809-9cb355204e45
-- title:
--   Step Basis: exists basis
-- statement:
--   The Step Basis construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L140-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L140-L158

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_48.hex_fc.Thm_GlobalTheory_LieMet_left_pushE
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_ThetaReal_UnivBasis_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ValuesTorsion_exists_basis
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv TanM)
open scoped MonObj
open GlobalTheory.LieMet (tanOf isTan_tv tan_ext pushE left_pushE isTan_map)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.LocM.StepBasis.exists_basis : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z Z' : Mdl Y i₀) (σ : E →+* ℂ) (r : ℕ) (hr : r ≤ Dw.mult σ), Step.Holds ⟨Z, Lat.top Z, σ, r, hr⟩ Z' → ∀ x : Z'.X, ∃ (U : Z'.X.Opens) (hU : IsAffineOpen U) (n : ℕ) (v : Fin n → (Sp (DualNumber Γ(Z'.X, U)) ⟶ (Y Z'.i).t.G.left)), x ∈ U ∧ (∀ j, IsTanAtG (Y Z'.i).t (hU.fromSpec ≫ Z'.π) (v j)) ∧ (∀ u, IsTanAtG (Y Z'.i).t (hU.fromSpec ≫ Z'.π) u → ∃! cf, IsCombAtG (Y Z'.i).t (hU.fromSpec ≫ Z'.π) v cf u) ∧ ∀ (k : Type) [Field k] (φ : Γ(Z'.X, U) →+* k) (u : Vecs Dw (Y Z'.i).t k), Z'.FlagAt (spMap φ ≫ hU.fromSpec) u → ∀ i : Fin (Dw.mult σ), (i : ℕ) < r → ∃ cf : Fin n → k, (∀ j : Fin n, r ≤ (j : ℕ) → cf j = 0) ∧ IsCombAtG (Y Z'.i).t ((spMap φ ≫ hU.fromSpec) ≫ Z'.π) (fun j => spMap (Formalism.L2.Pj.dualMap φ) ≫ v j) cf (u σ i) := by sorry
