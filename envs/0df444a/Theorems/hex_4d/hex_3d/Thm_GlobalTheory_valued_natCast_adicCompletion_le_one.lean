-- Prove2me | Theorems.hex_4d.hex_3d.Thm_GlobalTheory_valued_natCast_adicCompletion_le_one
-- name    : GlobalTheory.valued_natCast_adicCompletion_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:24:51.432719+00:00
-- url     : https://prove2.me/theorems/4d3d1929-752f-40df-bda6-d0f9577470d5
-- title:
--   Global Theory: valued nat Cast adic Completion le one
-- statement:
--   The Global Theory construction uses the valued nat Cast adic Completion le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedNatCastAdicCompletionLeOne.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedNatCastAdicCompletionLeOne.lean#L8-L16

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedNatCastAdicCompletionLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2
open GlobalTheory

theorem GlobalTheory.valued_natCast_adicCompletion_le_one :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (N : ℕ),
    Valued.v ((N : v.adicCompletion F)) ≤ 1 := by sorry
