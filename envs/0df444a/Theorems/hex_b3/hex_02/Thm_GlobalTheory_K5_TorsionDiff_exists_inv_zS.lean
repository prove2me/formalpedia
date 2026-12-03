-- Prove2me | Theorems.hex_b3.hex_02.Thm_GlobalTheory_K5_TorsionDiff_exists_inv_zS
-- name    : GlobalTheory.K5.TorsionDiff.exists_inv_zS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:49.88736+00:00
-- url     : https://prove2.me/theorems/b30283c5-9b0d-5794-964d-e485af852b7e
-- title:
--   Torsion Diff: exists inv z S
-- statement:
--   The Torsion Diff construction uses the exists inv z S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionKaehlerSpanDlogIndep.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionKaehlerSpanDlogIndep.lean#L22-L27

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOfSmulMkEqZero
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDOfPowEq
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TorsionDiff

theorem GlobalTheory.K5.TorsionDiff.exists_inv_zS {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
    (T : Tower p Ω) (n : ℕ) : ∃ zi, zS T n * zi = 1 := by sorry
