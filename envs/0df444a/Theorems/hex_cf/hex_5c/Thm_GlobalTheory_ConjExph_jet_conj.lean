-- Prove2me | Theorems.hex_cf.hex_5c.Thm_GlobalTheory_ConjExph_jet_conj
-- name    : GlobalTheory.ConjExph.jet_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:05:27.81209+00:00
-- url     : https://prove2.me/theorems/cf5cca1b-cf56-5946-b11e-6eaa25883819
-- title:
--   Conj Exph: jet conj
-- statement:
--   The Conj Exph construction uses the jet conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L156-L169

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
import Definitions.hex_92.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemConjChartSource
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.ConjChart
open GlobalTheory GlobalTheory.ConjExph

theorem GlobalTheory.ConjExph.jet_conj (d : ℕ) (b b' : V d → Matrix (Fin d) (Fin d) ℂ) (O : Set (V d)) (hO : IsOpen O)
    (hb : ∀ v ∈ O, b' v = (b (conjV d v)).map (starRingEnd ℂ)) (n : ℕ) (z : V d) (hz : z ∈ O) (ξ : V d) :
    jet b' n (z, ξ) = conjV d (jet b n (conjV d z, conjV d ξ)) := by sorry
