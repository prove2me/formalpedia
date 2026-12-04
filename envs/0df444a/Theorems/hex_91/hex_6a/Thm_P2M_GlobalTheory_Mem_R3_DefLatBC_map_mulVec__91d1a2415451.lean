-- Prove2me | Theorems.hex_91.hex_6a.Thm_P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451
-- name    : P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:52:20.423296+00:00
-- url     : https://prove2.me/theorems/916afa4e-1a93-52d2-a63d-1a029c364bee
-- title:
--   P2 M Global Theory Mem R3 Def Lat BC map mul Vec  91d1a2415451: P2 M Global Theory Mem R3 Def Lat BC map mul Vec  91d1a2415451
-- statement:
--   The P2 M Global Theory Mem R3 Def Lat BC map mul Vec  91d1a2415451 construction uses the P2 M Global Theory Mem R3 Def Lat BC map mul Vec  91d1a2415451 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L64-L67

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
variable {K K' : Type} [Field K] [Field K']

theorem P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451 (φ : K →+* K') {n d : ℕ} (E : Matrix (Fin n) (Fin d) K) (x : Fin d → K) :
    (E.map φ) *ᵥ (fun k => φ (x k)) = fun k => φ ((E *ᵥ x) k) := by sorry

alias «GlobalTheory».«Mem».«R3».«DefLatBC».«map_mulVec'» := P2M_GlobalTheory_Mem_R3_DefLatBC_map_mulVec__91d1a2415451
