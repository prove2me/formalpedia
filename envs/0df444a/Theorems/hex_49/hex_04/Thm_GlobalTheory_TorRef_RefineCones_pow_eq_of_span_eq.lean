-- Prove2me | Theorems.hex_49.hex_04.Thm_GlobalTheory_TorRef_RefineCones_pow_eq_of_span_eq
-- name    : GlobalTheory.TorRef.RefineCones.pow_eq_of_span_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:44.394005+00:00
-- url     : https://prove2.me/theorems/490468d3-8dac-53cf-9850-25842d3f4726
-- title:
--   Refine Cones: pow eq of span eq
-- statement:
--   The Refine Cones construction uses the pow eq of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConesOfPhiDivisor.lean#L18-L22

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_0a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEqMonomialBoundaryFormStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEqStatement
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGeneratedStatement
import Definitions.hex_20.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConesOfPhiDivisor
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.RefineCones

theorem GlobalTheory.TorRef.RefineCones.pow_eq_of_span_eq {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {n n' : ℕ}
    (h : Ideal.span {ϖ ^ n} = Ideal.span {ϖ ^ n'}) : n = n' := by sorry
