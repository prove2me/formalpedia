-- Prove2me | Theorems.hex_90.hex_40.Thm_GlobalTheory_FockParseval_dense_span_unitMono
-- name    : GlobalTheory.FockParseval.dense_span_unitMono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:29:15.175694+00:00
-- url     : https://prove2.me/theorems/90402c82-1b05-530a-8001-79b99a9d7aa2
-- title:
--   Fock Parseval: dense span unit Mono
-- statement:
--   The Fock Parseval construction uses the dense span unit Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L39-L51

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_8f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FockParseval
open MvPolynomial GlobalTheory.FockSeq
variable {σ : Type} [DecidableEq σ]

theorem GlobalTheory.FockParseval.dense_span_unitMono (F : Fock σ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (unitMono F))).topologicalClosure := by sorry
