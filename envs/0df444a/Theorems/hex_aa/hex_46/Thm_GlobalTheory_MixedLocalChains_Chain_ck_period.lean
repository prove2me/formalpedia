-- Prove2me | Theorems.hex_aa.hex_46.Thm_GlobalTheory_MixedLocalChains_Chain_ck_period
-- name    : GlobalTheory.MixedLocalChains.Chain.ck_period
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T03:38:37.214335+00:00
-- url     : https://prove2.me/theorems/aa46e7ee-269c-5f1b-9e4e-2b0ae161330e
-- title:
--   Chain: ck period
-- statement:
--   The Chain construction uses the ck period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkChainPeriodicRelation.lean#L42-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkChainPeriodicRelation.lean#L42-L135

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScalingStatement
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScalingStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_LogDR_IsNabla_smul
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_60.hex_08.Thm_GlobalTheory_PolFan_IsFine_smul
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_b5.hex_41.Thm_GlobalTheory_VVRank_natCast_ne_zero
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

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
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.ChainPeriod

theorem GlobalTheory.MixedLocalChains.Chain.ck_period : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (ι : Type) (φ : ι → ι) (o : ℕ) (Ch : Chain p B φ o), (∀ τ, φ^[o] τ = τ) → ∀ (k : ℕ) (La : ι → PicSym B.X →ₗ[ℚ] ℚ), (∀ τ, La τ = ckP p (GlobalTheory.Vert.Model.GenIso.smul (Ch.lw τ).E' (p : O) (GlobalTheory.Vert.natCast_ne_zero O p)) (Ch.lw τ).r k) → ∀ τ, (1 - ((p : ℚ) ^ (o * k))⁻¹) • ((Ch.oo τ).ck p k - (Ch.lw τ).ck p k + ((p : ℚ) - 1)⁻¹ • La τ) = ∑ n ∈ Finset.range o, ((p : ℚ) ^ ((n + 1) * k))⁻¹ • La (φ^[n + 1] τ) := by sorry
