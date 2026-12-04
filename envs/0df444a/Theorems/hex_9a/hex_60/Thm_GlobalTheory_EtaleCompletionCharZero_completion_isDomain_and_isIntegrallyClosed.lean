-- Prove2me | Theorems.hex_9a.hex_60.Thm_GlobalTheory_EtaleCompletionCharZero_completion_isDomain_and_isIntegrallyClosed
-- name    : GlobalTheory.EtaleCompletionCharZero.completion_isDomain_and_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:44:58.669235+00:00
-- url     : https://prove2.me/theorems/9a60d0dd-6d15-5c26-b777-b5afdb43bc61
-- title:
--   Etale Completion Char Zero: completion is Domain and is Integrally Closed
-- statement:
--   The Etale Completion Char Zero construction uses the completion is Domain and is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletionNormalOfUnramified.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletionNormalOfUnramified.lean#L11-L37

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteUnramifiedExtension
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramified
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_AnalyticNormality_completion_isDomain_and_isIntegrallyClosed
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory GlobalTheory.EtaleCompletionCharZero

theorem GlobalTheory.EtaleCompletionCharZero.completion_isDomain_and_isIntegrallyClosed :
    ∀ (D T : Type) [CommRing D] [IsDomain D] [IsLocalRing D] [IsIntegrallyClosed D] [CharZero D]
      [Algebra.EssFiniteType ℤ D] [CommRing T] [IsLocalRing T] (h : D →+* T),
      IsNoetherianRing T → IsLocalHom h → h.Flat → (maximalIdeal D).map h = maximalIdeal T →
      ((residue T).comp h).Finite → ((residue T).comp h).FormallyUnramified →
      IsDomain (AdicCompletion (maximalIdeal T) T) ∧
        IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) := by sorry
