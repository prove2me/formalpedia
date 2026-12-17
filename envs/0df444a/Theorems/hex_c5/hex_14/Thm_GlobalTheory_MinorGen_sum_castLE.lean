-- Prove2me | Theorems.hex_c5.hex_14.Thm_GlobalTheory_MinorGen_sum_castLE
-- name    : GlobalTheory.MinorGen.sum_castLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:48:28.576166+00:00
-- url     : https://prove2.me/theorems/c514ed7a-dd4b-5c56-949b-60497786f0b1
-- title:
--   Minor Gen: sum cast LE
-- statement:
--   The Minor Gen construction uses the sum cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionGeneratesAtPoint.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionGeneratesAtPoint.lean#L14-L22

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_fe.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPoint
import Theorems.hex_dc.hex_ff.Thm_Formalism_L2_Pj_sum_castLE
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.MinorGen

theorem GlobalTheory.MinorGen.sum_castLE {M : Type*} [AddCommMonoid M] {n i : ℕ} (h : i ≤ n) (F : Fin n → M)
    (hF : ∀ b : Fin n, i ≤ (b : ℕ) → F b = 0) : ∑ b, F b = ∑ j : Fin i, F (Fin.castLE h j) := by sorry
