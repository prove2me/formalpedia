-- Prove2me | Theorems.hex_ae.hex_03.Thm_P2M_GlobalTheory_ProjOrigin_chart__mem_chart_iff_8811e6acb4b5
-- name    : P2M_GlobalTheory_ProjOrigin_chart__mem_chart_iff_8811e6acb4b5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:40:49.782398+00:00
-- url     : https://prove2.me/theorems/ae03be78-5476-56a9-948a-0012c130f296
-- title:
--   P2 M Global Theory Proj Origin chart  mem chart iff 8811e6acb4b5: P2 M Global Theory Proj Origin chart  mem chart iff 8811e6acb4b5
-- statement:
--   The P2 M Global Theory Proj Origin chart  mem chart iff 8811e6acb4b5 construction uses the P2 M Global Theory Proj Origin chart  mem chart iff 8811e6acb4b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteNonemptyOffCharts.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteNonemptyOffCharts.lean#L19-L28

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonemptyOffCharts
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjOrigin
open ProjSpace

theorem P2M_GlobalTheory_ProjOrigin_chart__mem_chart_iff_8811e6acb4b5 (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) (j : {j // j ≠ i})
    (p : Sp (MvPolynomial {j // j ≠ i} R)) :
    chartι R N i p ∈ chart R N j.1 ↔ (X j : MvPolynomial {j // j ≠ i} R) ∉ p.asIdeal := by sorry

alias «GlobalTheory».«ProjOrigin».«chartι_mem_chart_iff» := P2M_GlobalTheory_ProjOrigin_chart__mem_chart_iff_8811e6acb4b5
