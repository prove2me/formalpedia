-- Prove2me | Theorems.hex_cc.hex_a0.Thm_GlobalTheory_DiscSpec_fin_mem_indForms
-- name    : GlobalTheory.DiscSpec.fin_mem_indForms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:35:03.569891+00:00
-- url     : https://prove2.me/theorems/cca05f13-e6cf-5b16-910d-87c9ddad1f08
-- title:
--   Disc Spec: fin mem ind Forms
-- statement:
--   The Disc Spec construction uses the fin mem ind Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsNormalisedOfIsDiscrete.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsNormalisedOfIsDiscrete.lean#L87-L103

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DiscSpec
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N a c d : ℕ} {n : Fin c → ℕ}

theorem GlobalTheory.DiscSpec.fin_mem_indForms {h : ∑ i, n i = N} {π : ∀ i, CuspSub E (n i)} {φ : Sm E N} (hφ : φ ∈ indForms h π)
    (x : GL (Fin N) (Af E)) : act (.fin x) φ ∈ indForms h π := by sorry
