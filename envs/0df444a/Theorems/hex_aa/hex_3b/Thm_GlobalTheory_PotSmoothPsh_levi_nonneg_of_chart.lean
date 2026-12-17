-- Prove2me | Theorems.hex_aa.hex_3b.Thm_GlobalTheory_PotSmoothPsh_levi_nonneg_of_chart
-- name    : GlobalTheory.PotSmoothPsh.levi_nonneg_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:08:47.040371+00:00
-- url     : https://prove2.me/theorems/aa3b0521-464f-5e74-a22f-3316f0a5ed78
-- title:
--   Pot Smooth Psh: levi nonneg of chart
-- statement:
--   The Pot Smooth Psh construction uses the levi nonneg of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L85-L95

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
variable {σ : F →+* ℂ} {m : Var.Met Y σ Δ}

theorem GlobalTheory.PotSmoothPsh.levi_nonneg_of_chart (hm : Var.mSmooth Y σ Δ m) {c c' : AlgChart Y.str σ Y.dim} {g : Y.Fnˣ}
    {y : Pts Y σ} (hy : y ∈ c.e.source) (hy' : y ∈ c'.e.source) (hg : y ∈ Var.eqnSet σ Δ g)
    (H : ∀ w, 0 ≤ c'.levi (m.wt g) y w) (ξ : Fin Y.dim → ℂ) : 0 ≤ c.levi (m.wt g) y ξ := by sorry
