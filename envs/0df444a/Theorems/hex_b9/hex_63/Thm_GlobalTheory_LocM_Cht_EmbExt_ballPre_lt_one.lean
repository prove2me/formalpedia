-- Prove2me | Theorems.hex_b9.hex_63.Thm_GlobalTheory_LocM_Cht_EmbExt_ballPre_lt_one
-- name    : GlobalTheory.LocM.Cht.EmbExt.ballPre_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:58:11.464309+00:00
-- url     : https://prove2.me/theorems/b9639fb2-2b18-5b26-a9b5-5e3243017d94
-- title:
--   Emb Ext: ball Pre lt one
-- statement:
--   The Emb Ext construction uses the ball Pre lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L28-L34

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt

theorem GlobalTheory.LocM.Cht.EmbExt.ballPre_lt_one {Ω C : Type} [Field Ω] [NormedField C] [IsUltrametricDist C] (ι : Ω →+* C) (x : Ω) :
    (ballPre ι).valuation x < 1 ↔ ‖ι x‖ < 1 := by sorry
