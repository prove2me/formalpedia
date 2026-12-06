-- Prove2me | Theorems.hex_60.hex_19.Thm_GlobalTheory_EmbedReadsValuation_norm_unit
-- name    : GlobalTheory.EmbedReadsValuation.norm_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:06.795272+00:00
-- url     : https://prove2.me/theorems/60198c3f-dfc5-53b8-ad78-516a0b842c92
-- title:
--   Embed Reads Valuation: norm unit
-- statement:
--   The Embed Reads Valuation construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L31-L37

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {C : Type} [NormedField C] (eF : FractionRing V →+* C)

theorem GlobalTheory.EmbedReadsValuation.norm_unit (h1 : ∀ a : V, ‖eF (algebraMap V _ a)‖ ≤ 1) (u : Vˣ) :
    ‖eF (algebraMap V _ (u : V))‖ = 1 := by sorry
