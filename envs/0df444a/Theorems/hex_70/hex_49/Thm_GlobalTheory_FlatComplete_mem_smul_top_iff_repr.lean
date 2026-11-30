-- Prove2me | Theorems.hex_70.hex_49.Thm_GlobalTheory_FlatComplete_mem_smul_top_iff_repr
-- name    : GlobalTheory.FlatComplete.mem_smul_top_iff_repr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:20:35.1432+00:00
-- url     : https://prove2.me/theorems/704976d2-1e53-5ee0-9cec-eac5d9fd063e
-- title:
--   Flat Complete: mem smul top iff repr
-- statement:
--   The Flat Complete construction uses the mem smul top iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsAdicCompleteOfFiniteBasis.lean#L9-L23

import Mathlib
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory.AdicColimit
open GlobalTheory GlobalTheory.FlatComplete

theorem GlobalTheory.FlatComplete.mem_smul_top_iff_repr {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M] [Fintype ι]
    (b : Module.Basis ι O M) (J : Ideal O) (x : M) :
    x ∈ J • (⊤ : Submodule O M) ↔ ∀ i, b.repr x i ∈ J := by sorry
