-- Prove2me | Theorems.hex_54.hex_c6.Thm_GlobalTheory_Mem_R3_DefLatBC_subE_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.subE_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:19.104749+00:00
-- url     : https://prove2.me/theorems/54c6e8d3-50d3-5cd9-a0fd-687a6300b2c2
-- title:
--   Def Lat BC: sub E base Change
-- statement:
--   The Def Lat BC construction uses the sub E base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L194-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L194-L226

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K'] [StarRing K] [StarRing K']

theorem GlobalTheory.Mem.R3.DefLatBC.subE_baseChange (φ : K →+* K') {n n' : ℕ} (C : Matrix (Fin n') (Fin n) K') (hC : Function.Injective C.mulVec)
    (W : Submodule K (Fin n → K)) (W' : Submodule K' (Fin n' → K'))
    (hW : W' = Submodule.span K' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (W : Set (Fin n → K)))) :
    ∃ A : Matrix (Fin (subDim W')) (Fin (subDim W)) K', Function.Bijective A.mulVec ∧
      subE W' * A = C * (subE W).map φ := by sorry
