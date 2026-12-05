-- Prove2me | Theorems.hex_b5.hex_f5.Thm_GlobalTheory_TwV_mem_locSp_of_natCast_smul_mem
-- name    : GlobalTheory.TwV.mem_locSp_of_natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:44:37.842854+00:00
-- url     : https://prove2.me/theorems/b5f55b5d-1f4b-5992-a1c7-c70a9951a8c1
-- title:
--   Tw V: mem loc Sp of nat Cast smul mem
-- statement:
--   The Tw V construction uses the mem loc Sp of nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemLocSpOfNatCastSmulMem.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemLocSpOfNatCastSmulMem.lean#L11-L21

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLocSpOfNatCastSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV
open NumberField
open scoped Matrix

theorem GlobalTheory.TwV.mem_locSp_of_natCast_smul_mem {E : Type} [Field E] [NumberField E] (W K : Type) [CommRing W] [Field K] [Algebra W K]
    (ρ : E →+* K) {N' : ℕ} (L' : Submodule (𝓞 E) (Fin N' → E)) (z : Fin N' → E) (s : ℕ) (hs : IsUnit (s : W))
    (hz : (s : E) • z ∈ L') : (fun k => ρ (z k)) ∈ locSp W ρ L' := by sorry
