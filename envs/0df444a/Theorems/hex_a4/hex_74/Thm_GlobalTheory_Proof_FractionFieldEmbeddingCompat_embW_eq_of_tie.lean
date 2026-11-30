-- Prove2me | Theorems.hex_a4.hex_74.Thm_GlobalTheory_Proof_FractionFieldEmbeddingCompat_embW_eq_of_tie
-- name    : GlobalTheory.Proof.FractionFieldEmbeddingCompat.embW_eq_of_tie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:57:48.019979+00:00
-- url     : https://prove2.me/theorems/a474bd12-ec5d-4871-84a9-ada63373a660
-- title:
--   Fraction Field Embedding Compat: emb W eq of tie
-- statement:
--   The Fraction Field Embedding Compat construction uses the emb W eq of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FractionFieldEmbeddingCompat.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FractionFieldEmbeddingCompat.lean#L19-L30

import Mathlib
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.FractionFieldEmbeddingCompat
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion

theorem GlobalTheory.Proof.FractionFieldEmbeddingCompat.embW_eq_of_tie {D : D7} {c : NChoice D} (h : NChTie D c) (w : D.what₂.places.Pl) (x : D.LL0) :
    c.embW w (x : D.what₂.LL) = fracExt c w (fracBase D (c.twI w) (embSide D (c.twI w) (c.sd w) x)) := by sorry
