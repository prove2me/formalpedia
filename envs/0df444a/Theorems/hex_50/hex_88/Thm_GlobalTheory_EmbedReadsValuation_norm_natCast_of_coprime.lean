-- Prove2me | Theorems.hex_50.hex_88.Thm_GlobalTheory_EmbedReadsValuation_norm_natCast_of_coprime
-- name    : GlobalTheory.EmbedReadsValuation.norm_natCast_of_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:04.965059+00:00
-- url     : https://prove2.me/theorems/50885c49-c99d-5bfc-a22e-2154834445f9
-- title:
--   Embed Reads Valuation: norm nat Cast of coprime
-- statement:
--   The Embed Reads Valuation construction uses the norm nat Cast of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L72-L75

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.EmbedReadsValuation

theorem GlobalTheory.EmbedReadsValuation.norm_natCast_of_coprime (l : ℕ) [Fact l.Prime] {n : ℕ} (hn : Nat.Coprime n l) : ‖(n : ℂ_[l])‖ = 1 := by sorry
