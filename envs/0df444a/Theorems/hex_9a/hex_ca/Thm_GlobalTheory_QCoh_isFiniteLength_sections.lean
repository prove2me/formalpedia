-- Prove2me | Theorems.hex_9a.hex_ca.Thm_GlobalTheory_QCoh_isFiniteLength_sections
-- name    : GlobalTheory.QCoh.isFiniteLength_sections
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:13.146152+00:00
-- url     : https://prove2.me/theorems/9aca4c1f-1845-54ee-bdaa-41202e86daf3
-- title:
--   QCoh: is Finite Length sections
-- statement:
--   The QCoh construction uses the is Finite Length sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L377-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L377-L389

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{u}} {F : X.Modules}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable [IsLocallyNoetherian X] [IsFiniteQC F]

theorem GlobalTheory.QCoh.isFiniteLength_sections (h : suppDim F ≤ 0) {U : X.Opens} (hU : IsAffineOpen U) :
    IsFiniteLength Γ(X, U) Γ(F, U) := by sorry
