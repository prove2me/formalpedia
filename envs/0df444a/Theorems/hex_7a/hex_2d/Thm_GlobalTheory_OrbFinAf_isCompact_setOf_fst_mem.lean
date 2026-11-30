-- Prove2me | Theorems.hex_7a.hex_2d.Thm_GlobalTheory_OrbFinAf_isCompact_setOf_fst_mem
-- name    : GlobalTheory.OrbFinAf.isCompact_setOf_fst_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:21.438829+00:00
-- url     : https://prove2.me/theorems/7a2d3e21-4153-5831-9699-998380a4e49b
-- title:
--   Orb Fin Af: is Compact set Of fst mem
-- statement:
--   The Orb Fin Af construction uses the is Compact set Of fst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryPointsAtPlaceFstMemCompact.lean#L10-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryPointsAtPlaceFstMemCompact.lean#L10-L73

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.isCompact_setOf_fst_mem (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p) :
    letI : TopologicalSpace (Qv v ⊗[ℚ] G.C) := moduleTopology (Qv v) (Qv v ⊗[ℚ] G.C);
    ∀ K : Set (Qv v ⊗[ℚ] G.C)ˣ, IsCompact K →
      IsCompact {d : Gv G v | (d : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 ∈ K} := by sorry
