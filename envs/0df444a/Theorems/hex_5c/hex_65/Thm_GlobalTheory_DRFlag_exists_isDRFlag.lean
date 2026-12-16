-- Prove2me | Theorems.hex_5c.hex_65.Thm_GlobalTheory_DRFlag_exists_isDRFlag
-- name    : GlobalTheory.DRFlag.exists_isDRFlag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T06:27:04.50078+00:00
-- url     : https://prove2.me/theorems/5c65fec1-1215-5796-baab-3e7f9f2bdc29
-- title:
--   DRFlag: exists is DRFlag
-- statement:
--   The DRFlag construction uses the exists is DRFlag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDeRhamFlag.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDeRhamFlag.lean#L172-L182

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZeroStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycleStatement
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAdaptedOfIntStepStatement
import Definitions.hex_f8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedNextStepTypeStatement
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedSubstepClosureStatement
import Definitions.hex_dc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedLinearPullbackStatement
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasPullbackPreservesStepStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedClosureLocalSystemStatement
import Definitions.hex_f8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfFullIntStepStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbeddingStatement
import Definitions.hex_de.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedEmbeddingStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlag
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_SS_WeakNeronEx_spMap_ev
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tau tau_le spMap_ev ev_res ev_spMap le_preimage_inf le_preimage_map le_preimage_mono le_preimage_comp tanPull initSpan mem_initSpan)
open GlobalTheory GlobalTheory.DRFlag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.DRFlag.exists_isDRFlag : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ Z : Mdl Y i₀, (∀ σ, Z.ty σ ⊆ Finset.range (Dw.mult σ + 1)) → ∃ Z', IsDRFlag Z Z' := by sorry
