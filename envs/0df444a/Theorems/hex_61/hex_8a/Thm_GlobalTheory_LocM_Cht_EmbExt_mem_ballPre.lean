-- Prove2me | Theorems.hex_61.hex_8a.Thm_GlobalTheory_LocM_Cht_EmbExt_mem_ballPre
-- name    : GlobalTheory.LocM.Cht.EmbExt.mem_ballPre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:52:17.952196+00:00
-- url     : https://prove2.me/theorems/618a2193-6bb6-5a72-8aea-342a587b4720
-- title:
--   Emb Ext: mem ball Pre
-- statement:
--   The Emb Ext construction uses the mem ball Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L21-L22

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

theorem GlobalTheory.LocM.Cht.EmbExt.mem_ballPre {Ω C : Type} [Field Ω] [NormedField C] [IsUltrametricDist C] (ι : Ω →+* C) (x : Ω) :
    x ∈ ballPre ι ↔ ‖ι x‖ ≤ 1 := by sorry
