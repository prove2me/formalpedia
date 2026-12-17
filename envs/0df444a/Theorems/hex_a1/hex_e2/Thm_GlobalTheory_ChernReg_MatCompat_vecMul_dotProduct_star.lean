-- Prove2me | Theorems.hex_a1.hex_e2.Thm_GlobalTheory_ChernReg_MatCompat_vecMul_dotProduct_star
-- name    : GlobalTheory.ChernReg.MatCompat.vecMul_dotProduct_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:51.675615+00:00
-- url     : https://prove2.me/theorems/a1e2d0e6-f87d-5e41-914d-a667d60f17e0
-- title:
--   Mat Compat: vec Mul dot Product star
-- statement:
--   The Mat Compat construction uses the vec Mul dot Product star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixChangeOfCoordinates.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixChangeOfCoordinates.lean#L19-L23

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinates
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.MatCompat
open Complex
variable {d : ℕ}

theorem GlobalTheory.ChernReg.MatCompat.vecMul_dotProduct_star (B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    (x ᵥ* B) ⬝ᵥ star x = ∑ k, ∑ l, B k l * x k * starRingEnd ℂ (x l) := by sorry
