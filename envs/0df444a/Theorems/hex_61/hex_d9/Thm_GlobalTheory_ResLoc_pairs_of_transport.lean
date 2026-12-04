-- Prove2me | Theorems.hex_61.hex_d9.Thm_GlobalTheory_ResLoc_pairs_of_transport
-- name    : GlobalTheory.ResLoc.pairs_of_transport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:43:14.669479+00:00
-- url     : https://prove2.me/theorems/61d97ff7-e142-535b-bdea-b11b055ec48b
-- title:
--   Res Loc: pairs of transport
-- statement:
--   The Res Loc construction uses the pairs of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PairsOfTransport.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PairsOfTransport.lean#L136-L143

import Mathlib
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftHasPointAtLocalisationSamePlace
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairsOfTransport
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory.LiftPoint
noncomputable section
open GlobalTheory GlobalTheory.ResLoc

theorem GlobalTheory.ResLoc.pairs_of_transport {D : D7} (i' : D.nd.Loc) (P' : D.naut.AV i') {μ : D.what₂.Tup} {j : ℕ} (hμ : μ = D.nd.mu i')
    (hj : j = D.nd.j i') (V : Submodule ℂ (D.what₂.Mt μ j))
    (hV : V.map (GlobalTheory.EtaJoin.TypeSum.eqvMt hμ hj).toLinearMap = D.naut.typeV i' P') {σ : D.what₂.FT}
    (h : ∃ f ∈ D.what₂.isot j σ, ∃ F ∈ V, inner ℂ F (D.what₂.thetaT μ j f) ≠ 0) : GlobalTheory.ThetaExh.Pairs D.nd D.naut i' σ P' := by sorry
