-- Prove2me | Theorems.hex_6b.hex_96.Thm_PositivityTheory_Xgp_c_sqsys_elim_gen
-- name    : PositivityTheory.Xgp.c_sqsys.elim_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:18:54.552225+00:00
-- url     : https://prove2.me/theorems/6b966cad-927c-571a-b83f-239443daae5a
-- title:
--   c sqsys: elim gen
-- statement:
--   The c sqsys construction uses the elim gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapsToTwoFlagFramesOrthogonalOfIsometry.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapsToTwoFlagFramesOrthogonalOfIsometry.lean#L11-L30

import Mathlib
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys

theorem PositivityTheory.Xgp.c_sqsys.elim_gen {K K' : Type} [Fintype K] [Fintype K'] {ι : K → Type} {ι' : K' → Type} [∀ k, Fintype (ι k)]
    [∀ k, Fintype (ι' k)] {P : Ideal (MRing ι)} {P' : Ideal (MRing ι')} {n : ℕ} (Pt : Ideal (MRing (Sum.elim ι ι')))
    (hPt : IsArithVar Pt (n + 1)) (hP : IsArithVar P (n + 1)) (h1 : imageZ inlV Pt = P) (h2 : imageZ inrV Pt = P')
    (J : Ideal (MRing ι')) (hJ : IsMultiHomogIdeal J) (hn : ¬ J ≤ P') :
    ∃ (g : MRing ι) (dg : K → ℕ), IsMultiHomog g dg ∧ g ∉ P ∧
      ∀ z w, z ∈ mcPts J → pairV w z ∈ mcPts Pt → eval w (map (Int.castRingHom ℂ) g) = 0 := by sorry
