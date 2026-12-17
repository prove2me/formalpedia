-- Prove2me | Theorems.hex_bf.hex_58.Thm_GlobalTheory_ChernReg_JetSmooth_del_scale
-- name    : GlobalTheory.ChernReg.JetSmooth.del_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:39.629862+00:00
-- url     : https://prove2.me/theorems/bf58b3f2-23ed-5e7f-b5ed-92e7fada2465
-- title:
--   Jet Smooth: del scale
-- statement:
--   The Jet Smooth construction uses the del scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L107-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L107-L140

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.JetSmooth
variable {d : ℕ}

theorem GlobalTheory.ChernReg.JetSmooth.del_scale {U : Set (ReciprocityTheory.L2DbarEstimates.V d)} {f : ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) (t : ℂ) (n : ℕ)
    (hom : ∀ z ∈ U, ∀ ξ, f (z, t • ξ) = t ^ n • f (z, ξ)) {z : ReciprocityTheory.L2DbarEstimates.V d} (hz : z ∈ U)
    (ξ a v : ReciprocityTheory.L2DbarEstimates.V d) :
    del f (z, t • ξ) (a, t • v) = t ^ n • del f (z, ξ) (a, v) := by sorry
