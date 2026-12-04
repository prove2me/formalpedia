-- Prove2me | Theorems.hex_ab.hex_36.Thm_GlobalTheory_AmbTiePosDef_posDef_map_of_posAt
-- name    : GlobalTheory.AmbTiePosDef.posDef_map_of_posAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:49:51.149578+00:00
-- url     : https://prove2.me/theorems/ab368321-5390-5ba4-a5b1-453977f5197e
-- title:
--   Amb Tie Pos Def: pos Def map of pos At
-- statement:
--   The Amb Tie Pos Def construction uses the pos Def map of pos At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefMapEmbeddingOfPositiveAtPlace.lean#L20-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefMapEmbeddingOfPositiveAtPlace.lean#L20-L66

import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_fa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.AmbTiePosDef
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.AmbTiePosDef.posDef_map_of_posAt [IsTotallyComplex K] {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K)
    (h : PosAt H v) : (H.map v.embedding).PosDef := by sorry
