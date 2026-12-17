-- Prove2me | Theorems.hex_c6.hex_03.Thm_GlobalTheory_ChernReg_jet_contDiffOn_and_homogeneous
-- name    : GlobalTheory.ChernReg.jet_contDiffOn_and_homogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:57.590655+00:00
-- url     : https://prove2.me/theorems/c6032162-af0f-5199-9e2d-5652a1a8b971
-- title:
--   Chern Reg: jet cont Diff On and homogeneous
-- statement:
--   The Chern Reg construction uses the jet cont Diff On and homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L169-L171

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.ChernReg.jet_contDiffOn_and_homogeneous : ∀ (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → (∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U) → (∀ v ∈ U, IsUnit (b v).det) → ∀ n, ContDiffOn ℝ ∞ (jet b n) (U ×ˢ Set.univ) ∧ ∀ z ∈ U, ∀ (t : ℂ) ξ, jet b n (z, t • ξ) = t ^ n • jet b n (z, ξ) := by sorry
