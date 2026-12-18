-- Prove2me | Theorems.hex_a8.hex_ac.Thm_GlobalTheory_CovCmp_vsum_cmp
-- name    : GlobalTheory.CovCmp.vsum_cmp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:08:52.857387+00:00
-- url     : https://prove2.me/theorems/a8acdfe5-1b70-55f4-829e-a0f06718449c
-- title:
--   Cov Cmp: vsum cmp
-- statement:
--   The Cov Cmp construction uses the vsum cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CovCmpMain.lean#L126-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CovCmpMain.lean#L126-L196

import Mathlib
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
import Definitions.hex_c7.hex_c8.Def_Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeOfLineBundles
import Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeGenericResidue
import Definitions.hex_ea.hex_68.Def_Development_AutomorphicArithmetic_DivisorFrames_ComparisonOfLineBundleSections
import Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
import Definitions.hex_26.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCovers
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_cd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjectiveStatement
import Definitions.hex_84.hex_e6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmpMain
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
open scoped Classical
open GlobalTheory GlobalTheory.CovCmp
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CovCmp.vsum_cmp (V₁ V₂ : Mean4O.Cover Y) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime]
    (hp : (p : 𝓞 F) ∈ v.asIdeal) {d : ℕ} (hd : Y.dim = d) (m₁ m₂ : ℕ) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (l₀ : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ)
    (l : Fin d → ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ)
    {N₁ : Fin d → LB V₁.X} (hN₁ : ∀ k, (N₁ k).IsLB) (s₁ : ∀ k, (N₁ k).ι → V₁.X.functionFieldˣ)
    (hs₁ : ∀ k v, CRead V₁ v (N₁ k) (s₁ k) fun e y => (m₁ : ℝ) * l k v e y)
    {M₁ : LB V₁.X} (hM₁ : M₁.IsLB) {r₁ : M₁.ι → V₁.X.functionFieldˣ} (hr₁ : IsRatSec M₁ r₁)
    (a₁ : ∀ v, CRead V₁ v M₁ r₁ fun e y => (m₁ : ℝ) * l₀ v e y)
    {N₂ : Fin d → LB V₂.X} (hN₂ : ∀ k, (N₂ k).IsLB) (s₂ : ∀ k, (N₂ k).ι → V₂.X.functionFieldˣ)
    (hs₂ : ∀ k v, CRead V₂ v (N₂ k) (s₂ k) fun e y => (m₂ : ℝ) * l k v e y)
    {M₂ : LB V₂.X} (hM₂ : M₂.IsLB) {r₂ : M₂.ι → V₂.X.functionFieldˣ} (hr₂ : IsRatSec M₂ r₂)
    (a₂ : ∀ v, CRead V₂ v M₂ r₂ fun e y => (m₂ : ℝ) * l₀ v e y) :
    vsum V₁ v p N₁ hM₁ hr₁ / ((V₁.deg : ℝ) * (m₁ : ℝ) ^ (d + 1)) =
      vsum V₂ v p N₂ hM₂ hr₂ / ((V₂.deg : ℝ) * (m₂ : ℝ) ^ (d + 1)) := by sorry
