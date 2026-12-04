-- Prove2me | Theorems.hex_c8.hex_57.Thm_GlobalTheory_AmbTiePosDef_hAt_single_single
-- name    : GlobalTheory.AmbTiePosDef.hAt_single_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:49:41.755573+00:00
-- url     : https://prove2.me/theorems/c857857f-b635-55a8-9316-170bc3c929c0
-- title:
--   Amb Tie Pos Def: h At single single
-- statement:
--   The Amb Tie Pos Def construction uses the h At single single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefMapEmbeddingOfPositiveAtPlace.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefMapEmbeddingOfPositiveAtPlace.lean#L16-L18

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

theorem GlobalTheory.AmbTiePosDef.hAt_single_single {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K) (i j : Fin n) :
    hAt H v (Pi.single i 1) (Pi.single j 1) = v.embedding (H i j) := by sorry
