-- Prove2me | Theorems.hex_ae.hex_60.Thm_GlobalTheory_Pst_BridgeInd_map_eq_of_mem_iff
-- name    : GlobalTheory.Pst.BridgeInd.map_eq_of_mem_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:35:00.329483+00:00
-- url     : https://prove2.me/theorems/ae609592-4fd7-5004-9c60-d6cc53336781
-- title:
--   Bridge Ind: map eq of mem iff
-- statement:
--   The Bridge Ind construction uses the map eq of mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L93-L101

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

theorem GlobalTheory.Pst.BridgeInd.map_eq_of_mem_iff {S S' : IntermediateField ℚ_[l] (Om l)} {g : GQ l} (h : ∀ x, x ∈ S ↔ g x ∈ S') :
    S' = S.map (g : Om l →ₐ[ℚ_[l]] Om l) := by sorry
