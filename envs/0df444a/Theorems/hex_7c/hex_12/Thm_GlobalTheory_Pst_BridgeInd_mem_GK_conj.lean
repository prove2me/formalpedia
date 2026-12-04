-- Prove2me | Theorems.hex_7c.hex_12.Thm_GlobalTheory_Pst_BridgeInd_mem_GK_conj
-- name    : GlobalTheory.Pst.BridgeInd.mem_GK_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:37:27.025693+00:00
-- url     : https://prove2.me/theorems/7c12d2e0-c07b-5c6d-90bd-fb1472210c1e
-- title:
--   Bridge Ind: mem GK conj
-- statement:
--   The Bridge Ind construction uses the mem GK conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean#L69-L76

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

theorem GlobalTheory.Pst.BridgeInd.mem_GK_conj {K K' : FinExt l} {g : GQ l} (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1) {h : GQ l}
    (hh : h ∈ GK K) : g * h * g⁻¹ ∈ GK K' := by sorry
