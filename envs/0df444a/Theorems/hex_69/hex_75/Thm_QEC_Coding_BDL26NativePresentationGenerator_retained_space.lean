-- Prove2me | Theorems.hex_69.hex_75.Thm_QEC_Coding_BDL26NativePresentationGenerator_retained_space
-- name    : QEC.Coding.BDL26NativePresentationGenerator.retained_space
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T23:41:47.664893+00:00
-- url     : https://prove2.me/theorems/69757a5f-d181-49e7-8c2d-090fa2769760
-- title:
--   BDL26 Native Presentation Generator: retained space
-- statement:
--   Combined retained output/prefix storage; shared frame references may be overcounted,
--   but no recursively nested address is copied into a local Code record.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L5169-L5190
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L5169-L5190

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

theorem QEC.Coding.BDL26NativePresentationGenerator.retained_space (S : OddScale) (n : ℕ) :
    prefixRecords S n+outputRecords (setupQ S n).1≤(n+1)*(inputRadius S n)^15 := by sorry
