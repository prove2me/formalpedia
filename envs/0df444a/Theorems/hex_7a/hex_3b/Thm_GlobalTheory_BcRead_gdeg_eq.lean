-- Prove2me | Theorems.hex_7a.hex_3b.Thm_GlobalTheory_BcRead_gdeg_eq
-- name    : GlobalTheory.BcRead.gdeg_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:00:57.950958+00:00
-- url     : https://prove2.me/theorems/7a3bf60b-2f75-5b23-b0c7-6a56f9dba64f
-- title:
--   Bc Read: gdeg eq
-- statement:
--   The Bc Read construction uses the gdeg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/RootSymSupport.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/RootSymSupport.lean#L39-L51

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ImaginaryRootNeZero
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_c4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeOfInducedBundle
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_84.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedLinearStatement
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_b2.hex_d6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootSymSupport
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_HermLB_Isometric_gdeg_eq
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.SwapTrue GlobalTheory.CoverNorm GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.BcRead
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.BcRead.gdeg_eq (hA : ArCalc) (V : Cover Y) (M : TrueGeo.Model Y)
    (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) {N : HermLB V.p} {N₀ : HermLB M.p} {f : Y.X → Y.Fn}
    {a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ} {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ}
    (h : Norms V N f a l) (h₀ : Norms (Cover.ofModel M hM) N₀ f a l) : gdeg N Y.dim = V.deg * gdeg N₀ Y.dim := by sorry
