-- Prove2me | Theorems.hex_a0.hex_6e.Thm_P2M_GlobalTheory_ConjExph_conjV_I_smul__9a38449bf319
-- name    : P2M_GlobalTheory_ConjExph_conjV_I_smul__9a38449bf319
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:19.4226+00:00
-- url     : https://prove2.me/theorems/a06e142c-524d-5c84-8107-38554634f1dc
-- title:
--   P2 M Global Theory Conj Exph conj V I smul  9a38449bf319: P2 M Global Theory Conj Exph conj V I smul  9a38449bf319
-- statement:
--   The P2 M Global Theory Conj Exph conj V I smul  9a38449bf319 construction uses the P2 M Global Theory Conj Exph conj V I smul  9a38449bf319 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemConjChartSource.lean#L90-L91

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

theorem P2M_GlobalTheory_ConjExph_conjV_I_smul__9a38449bf319 {d : ℕ} (v : V d) : conjV d (Complex.I • v) = -(Complex.I • conjV d v) := by sorry

alias «GlobalTheory».«ConjExph».«conjV_I_smul'» := P2M_GlobalTheory_ConjExph_conjV_I_smul__9a38449bf319
