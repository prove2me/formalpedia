-- Prove2me | Theorems.hex_70.hex_66.Thm_GlobalTheory_OrbFinAf_CompactOrbitVectors_continuous_tv
-- name    : GlobalTheory.OrbFinAf.CompactOrbitVectors.continuous_tv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:11.60802+00:00
-- url     : https://prove2.me/theorems/7066faf9-48b7-557f-8de3-1cc3a030341a
-- title:
--   Compact Orbit Vectors: continuous tv
-- statement:
--   The Compact Orbit Vectors construction uses the continuous tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L77-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L77-L90

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_5e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts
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
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.OrbFinAf.CompactOrbitVectors.continuous_tv (v : AwayP p) :
    @Continuous _ _ (moduleTopology (AfP p) (AfP p ⊗[ℚ] G.C)) (moduleTopology (Qv v) (Qv v ⊗[ℚ] G.C)) (tv G v) := by sorry
