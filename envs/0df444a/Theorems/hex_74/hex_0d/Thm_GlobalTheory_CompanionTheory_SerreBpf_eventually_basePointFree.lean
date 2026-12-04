-- Prove2me | Theorems.hex_74.hex_0d.Thm_GlobalTheory_CompanionTheory_SerreBpf_eventually_basePointFree
-- name    : GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:07.330189+00:00
-- url     : https://prove2.me/theorems/740d13a5-cfc9-5468-9dcc-67522c52b037
-- title:
--   Serre Bpf: eventually base Point Free
-- statement:
--   The Serre Bpf construction uses the eventually base Point Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperplaneTwistGloballyGenerated.lean#L19-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperplaneTwistGloballyGenerated.lean#L19-L53

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_bc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGenerated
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SerreBpf
open GlobalTheory.QCoh GlobalTheory.Twist CechPic GlobalTheory.LB

theorem GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree (Y : Var ℂ) (i : Fin (Y.N + 1))
    (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart ℂ Y.N i) (Δ : Y.Dv) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ (L : LB Y.X) (r : L.ι → Y.Fnˣ) (n : ℕ) (b : Fin n → L.Sec),
      L.IsLB ∧ Presents (Δ + m • Y.hyp hi) L r ∧ ⨆ j, nonzeroLocus (b j) = ⊤ := by sorry
