-- Prove2me | Theorems.hex_9c.hex_ba.Thm_QEC_Coding_BDL26NativePresentationGenerator_mapQ_cost_le
-- name    : QEC.Coding.BDL26NativePresentationGenerator.mapQ_cost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T23:46:26.020471+00:00
-- url     : https://prove2.me/theorems/9cbabfbd-0383-43a4-a6ef-83d2690b37b1
-- title:
--   BDL26 Native Presentation Generator: map Q cost le
-- statement:
--   The BDL26 Native Presentation Generator construction uses the map Q cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L77-L85
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L77-L85

import Definitions.hex_5e.hex_a9.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_InputSize
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativePresentationGenerator
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RXLocalReplacement hiding Two
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26RandomPerturbation

theorem QEC.Coding.BDL26NativePresentationGenerator.mapQ_cost_le {A B : Type*} (f : A → Query B) (as : List A) (c : ℕ)
    (hc : ∀ a ∈ as, (f a).2 ≤ c) : (mapQ f as).2 ≤ (c+1)*as.length := by sorry
