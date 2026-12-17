-- Prove2me | Theorems.hex_87.hex_4a.Thm_GlobalTheory_ConjExph_del_conj_scalar
-- name    : GlobalTheory.ConjExph.del_conj_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:46.516301+00:00
-- url     : https://prove2.me/theorems/874a7c22-b27d-5dc1-99f8-860113dbbb05
-- title:
--   Conj Exph: del conj scalar
-- statement:
--   The Conj Exph construction uses the del conj scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L112-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L112-L124

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
import Definitions.hex_92.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemConjChartSource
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
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.ConjChart
open GlobalTheory GlobalTheory.ConjExph

theorem GlobalTheory.ConjExph.del_conj_scalar {d : ℕ} (h : V d → ℂ) (z ξ : V d) :
    del (fun v => starRingEnd ℂ (h (conjV d v))) z ξ = starRingEnd ℂ (del h (conjV d z) (conjV d ξ)) := by sorry
