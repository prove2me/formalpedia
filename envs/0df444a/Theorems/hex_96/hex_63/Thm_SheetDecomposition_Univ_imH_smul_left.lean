-- Prove2me | Theorems.hex_96.hex_63.Thm_SheetDecomposition_Univ_imH_smul_left
-- name    : SheetDecomposition.Univ.imH_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:44.838251+00:00
-- url     : https://prove2.me/theorems/96638a8e-ec90-5952-aeb1-4bb11ba92479
-- title:
--   Univ: im H smul left
-- statement:
--   The Univ construction uses the im H smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifUnivA.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifUnivA.lean#L18-L20

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_b7.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open SheetDecomposition SheetDecomposition.Univ

theorem SheetDecomposition.Univ.imH_smul_left {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (z w : Fin g → ℂ) :
    ((r • z) ⬝ᵥ M *ᵥ star w).im = r * (z ⬝ᵥ M *ᵥ star w).im := by sorry
