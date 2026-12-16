-- Prove2me | Theorems.hex_5c.hex_5f.Thm_GlobalTheory_ChartCone_isCN_chartRing
-- name    : GlobalTheory.ChartCone.isCN_chartRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:50:37.275954+00:00
-- url     : https://prove2.me/theorems/5c5fd2bb-9d1d-5126-b73f-997f3dec690c
-- title:
--   Chart Cone: is CN chart Ring
-- statement:
--   The Chart Cone construction uses the is CN chart Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtOfToricChart.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtOfToricChart.lean#L18-L22

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultipleStatement
import Definitions.hex_ea.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionCompIsoStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRingFormallyUnramifiedStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ChartCone

theorem GlobalTheory.ChartCone.isCN_chartRing (k : Type) [Field k] (m e : ℕ) [CharZero (ChartRing k m e)] : IsCN (ChartRing k m e) := by sorry
