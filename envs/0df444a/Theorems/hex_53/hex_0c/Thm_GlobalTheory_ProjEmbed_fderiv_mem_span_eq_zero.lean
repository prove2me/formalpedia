-- Prove2me | Theorems.hex_53.hex_0c.Thm_GlobalTheory_ProjEmbed_fderiv_mem_span_eq_zero
-- name    : GlobalTheory.ProjEmbed.fderiv_mem_span_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:02:51.921133+00:00
-- url     : https://prove2.me/theorems/530cc657-10cc-5988-9eaf-b1e8cfc66849
-- title:
--   Proj Embed: fderiv mem span eq zero
-- statement:
--   The Proj Embed construction uses the fderiv mem span eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactProjectiveAnalytic.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactProjectiveAnalytic.lean#L21-L49

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_95.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatioStatement
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveProjectiveEmbeddingStatement
import Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactProjectiveAnalytic
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open scoped LinearAlgebra.Projectivization
open GlobalTheory GlobalTheory.ProjEmbed

theorem GlobalTheory.ProjEmbed.fderiv_mem_span_eq_zero (d M : ℕ) (g : (Fin d → ℂ) → Fin M → ℂ) (z0 : Fin d → ℂ)
    (a0 : Fin M) (Ψ : Fin d → (Fin M → ℂ) → ℂ) (hg : DifferentiableAt ℂ g z0)
    (hΨ : ∀ b, DifferentiableAt ℂ (Ψ b) (g z0)) (he : ∀ b, ∀ᶠ z in 𝓝 z0, z b = Ψ b (g z))
    (h1 : ∀ᶠ z in 𝓝 z0, g z a0 = 1) (v : Fin d → ℂ)
    (hv : fderiv ℂ g z0 v ∈ Submodule.span ℂ {g z0}) : v = 0 := by sorry
