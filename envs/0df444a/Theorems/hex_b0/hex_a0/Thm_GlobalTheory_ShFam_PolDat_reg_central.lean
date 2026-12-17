-- Prove2me | Theorems.hex_b0.hex_a0.Thm_GlobalTheory_ShFam_PolDat_reg_central
-- name    : GlobalTheory.ShFam.PolDat.reg_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:29.9009+00:00
-- url     : https://prove2.me/theorems/b0a0aa53-8e79-52f7-9dfa-4242e9611f21
-- title:
--   Pol Dat: reg central
-- statement:
--   The Pol Dat construction uses the reg central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemSupportBDIff.lean#L356-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemSupportBDIff.lean#L356-L362

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
variable {Φ} (hm : ∀ k, Mets (Φ.C k) (cxSt D.what₂.LL)) (h0 : RefMets Φ)
open GlobalTheory.ShFam.PolDat
variable {hm h0} (P : PolDat s Φ hm h0)
variable (k : s.Comp) (σ : D.what₂.LL →+* ℂ)

theorem GlobalTheory.ShFam.PolDat.reg_central {u : D.what₂.Tau → Fin N → ℝ} (hu : ∀ τ a b, u τ a = u τ b) (t : ℝ) {y : Pts (Φ.C k).Y σ}
    (hy : y ∈ offBd Φ k σ) : P.reg k σ u t y = phW hm h0 k σ u y := by sorry
