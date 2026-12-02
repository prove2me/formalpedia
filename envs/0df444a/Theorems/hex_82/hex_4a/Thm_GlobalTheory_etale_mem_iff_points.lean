-- Prove2me | Theorems.hex_82.hex_4a.Thm_GlobalTheory_etale_mem_iff_points
-- name    : GlobalTheory.etale_mem_iff_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:25:03.790533+00:00
-- url     : https://prove2.me/theorems/824a20bb-8dbc-59d7-8f5b-4e7706342eb4
-- title:
--   Global Theory: etale mem iff points
-- statement:
--   The Global Theory construction uses the etale mem iff points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMemIffPoints.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMemIffPoints.lean#L7-L21

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMemIffPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.etale_mem_iff_points : ∀ (U : Scheme.{0}) (S : Sieve U), S ∈ Scheme.etaleTopology.{0} U ↔
    ∀ u : U, ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V), Etale j ∧ j v = u ∧ S.arrows j := by sorry
