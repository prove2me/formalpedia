-- Prove2me | Theorems.hex_7d.hex_5c.Thm_GlobalTheory_Mem_R3_DefLatBC_hform_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.hform_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:48:39.099902+00:00
-- url     : https://prove2.me/theorems/7d5c2bdf-5c34-578e-8bbf-b6d9a231de16
-- title:
--   Def Lat BC: hform base Change
-- statement:
--   The Def Lat BC construction uses the hform base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L282-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L282-L288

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

theorem GlobalTheory.Mem.R3.DefLatBC.hform_baseChange (φ : K →+* K') (hφ : ∀ x : K, φ (star x) = star (φ x)) {n n' : ℕ}
    (C : Matrix (Fin n') (Fin n) K')
    (H : Matrix (Fin n) (Fin n) K) (H' : Matrix (Fin n') (Fin n') K') (hH : Cᴴ * H' * C = H.map φ) (x y : Fin n → K) :
    hform H' (C *ᵥ (fun k => φ (x k))) (C *ᵥ (fun k => φ (y k))) = φ (hform H x y) := by sorry
