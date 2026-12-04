-- Prove2me | Theorems.hex_63.hex_4f.Thm_GlobalTheory_Mem_R3_DefLatBC_map_conjTranspose
-- name    : GlobalTheory.Mem.R3.DefLatBC.map_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:16.146904+00:00
-- url     : https://prove2.me/theorems/634f4db4-b4ec-571d-a368-94405fd37e97
-- title:
--   Def Lat BC: map conj Transpose
-- statement:
--   The Def Lat BC construction uses the map conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L228-L231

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

theorem GlobalTheory.Mem.R3.DefLatBC.map_conjTranspose (φ : K →+* K') (hφ : ∀ x : K, φ (star x) = star (φ x)) {n d : ℕ} (E : Matrix (Fin n) (Fin d) K) :
    (E.map φ)ᴴ = Eᴴ.map φ := by sorry
