-- Prove2me | Theorems.hex_c3.hex_84.Thm_GlobalTheory_CompanionTheory_ChernMass_chernInt_eq_of_presents
-- name    : GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_presents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:30:54.188689+00:00
-- url     : https://prove2.me/theorems/c384c5cb-6b52-5a1f-9875-3251fd588e4b
-- title:
--   Chern Mass: chern Int eq of presents
-- statement:
--   The Chern Mass construction uses the chern Int eq of presents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPresentationIndep.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPresentationIndep.lean#L13-L20

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_22.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralWeightIndepStatement
import Definitions.hex_2a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransferStatement
import Definitions.hex_4b.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationIndep
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernMass

theorem GlobalTheory.CompanionTheory.ChernMass.chernInt_eq_of_presents (Y : Var ℂ) (Δ : Y.Dv) (L L' : LB Y.X) (r : L.ι → Y.Fnˣ)
    (r' : L'.ι → Y.Fnˣ) (hL : Presents Δ L r) (hL' : Presents Δ L' r')
    (φ : Weight Y.str (RingHom.id ℂ) L) (ψ : Weight Y.str (RingHom.id ℂ) L')
    (hφ : φ.IsCInf) (hψ : ψ.IsCInf) :
    φ.chernInt Y.dim Set.univ (fun _ => 1) = ψ.chernInt Y.dim Set.univ (fun _ => 1) := by sorry
