-- Prove2me | Theorems.hex_ba.hex_62.Thm_GlobalTheory_Pst_BridgeInd_finrank_eq_of_mem_iff
-- name    : GlobalTheory.Pst.BridgeInd.finrank_eq_of_mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:17.268622+00:00
-- url     : https://prove2.me/theorems/ba629dee-46c9-50e7-9fea-8ef873d5fc6e
-- title:
--   Bridge Ind: finrank eq of mem iff
-- statement:
--   The Bridge Ind construction uses the finrank eq of mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L86-L91

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.Pst.BridgeInd.finrank_eq_of_mem_iff {LL M : Type} [Field LL] [AddCommGroup M] [Module LL M] (Φ : M ≃ₗ[LL] M)
    (S S' : Submodule LL M) (h : ∀ x, x ∈ S ↔ Φ x ∈ S') : finrank LL ↥S = finrank LL ↥S' := by sorry
