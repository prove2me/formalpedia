-- Prove2me | Theorems.hex_73.hex_8d.Thm_GlobalTheory_KummerEisensteinGalois_LevelT_dvd_castHom_val_iff
-- name    : GlobalTheory.KummerEisensteinGalois.LevelT.dvd_castHom_val_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:39:52.123794+00:00
-- url     : https://prove2.me/theorems/738d1c6f-3375-4a1f-8c6e-9b07161f7246
-- title:
--   Level T: dvd cast Hom val iff
-- statement:
--   The Level T construction uses the dvd cast Hom val iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinPieceUnitSetLevelSuccEq.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinPieceUnitSetLevelSuccEq.lean#L50-L53

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Definitions.hex_ca.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistributionStatement
import Definitions.hex_43.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibreStatement
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.LevelT

theorem GlobalTheory.KummerEisensteinGalois.LevelT.dvd_castHom_val_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (x : ZMod (p ^ (n + 1))) :
    p ∣ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x).val ↔ p ∣ x.val := by sorry
