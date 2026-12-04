-- Prove2me | Theorems.hex_96.hex_3b.Thm_GlobalTheory_GKUnitaryRankOne_transv_mem_GU
-- name    : GlobalTheory.GKUnitaryRankOne.transv_mem_GU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:09.9269+00:00
-- url     : https://prove2.me/theorems/963b0138-7d3d-57f5-972d-6af50a72a6a1
-- title:
--   GKUnitary Rank One: transv mem GU
-- statement:
--   The GKUnitary Rank One construction uses the transv mem GU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L21-L37

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKUnitaryRankOne
variable {L : Type} [Field L]

theorem GlobalTheory.GKUnitaryRankOne.transv_mem_GU (σ : L →+* L) {n : ℕ} (i j : Fin n) (hij : i ≠ j) (hr : i.rev = j) (c : L)
    (hc : σ c = -c) : transv i j hij c ∈ GU σ n := by sorry
