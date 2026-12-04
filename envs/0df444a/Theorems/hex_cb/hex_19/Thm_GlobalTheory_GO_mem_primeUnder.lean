-- Prove2me | Theorems.hex_cb.hex_19.Thm_GlobalTheory_GO_mem_primeUnder
-- name    : GlobalTheory.GO.mem_primeUnder
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:48.877833+00:00
-- url     : https://prove2.me/theorems/cb190b9a-d59a-5366-bab3-fd9aef8bb110
-- title:
--   GO: mem prime Under
-- statement:
--   The GO construction uses the mem prime Under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfCore.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfCore.lean#L20-L21

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLiftStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbeddingStatement
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrimeStatement
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadraticStatement
import Definitions.hex_55.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrderStatement
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO

theorem GlobalTheory.GO.mem_primeUnder {E : Type} [Field E] [NumberField E] (g : E ≃ₐ[ℚ] E) (Q : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    x ∈ (primeUnder g Q).asIdeal ↔ g • x ∈ Q.asIdeal := by sorry
