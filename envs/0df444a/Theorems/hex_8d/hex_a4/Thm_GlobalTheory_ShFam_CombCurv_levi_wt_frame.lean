-- Prove2me | Theorems.hex_8d.hex_a4.Thm_GlobalTheory_ShFam_CombCurv_levi_wt_frame
-- name    : GlobalTheory.ShFam.CombCurv.levi_wt_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:54:44.405462+00:00
-- url     : https://prove2.me/theorems/8da4a815-352c-5b6e-843d-41cb8fa56562
-- title:
--   Comb Curv: levi wt frame
-- statement:
--   The Comb Curv construction uses the levi wt frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombSmoothCurv.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombSmoothCurv.lean#L20-L25

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CombCurv
open ReciprocityTheory.L2DbarEstimates
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.ShFam.CombCurv.levi_wt_frame {Δ : Y.Dv} {m : Var.Met Y σ Δ} (hm : Var.mSmooth Y σ Δ m) {c : AlgChart Y.str σ Y.dim}
    {g g' : Y.Fnˣ} {y : Pts Y σ} (hy : y ∈ c.e.source) (hg : y ∈ Var.eqnSet σ Δ g) (hg' : y ∈ Var.eqnSet σ Δ g')
    (ξ : Fin Y.dim → ℂ) : c.levi (m.wt g') y ξ = c.levi (m.wt g) y ξ := by sorry
