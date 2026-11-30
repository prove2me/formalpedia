-- Prove2me | Theorems.hex_78.hex_eb.Thm_GlobalTheory_ModuLR_jS_eq_comp
-- name    : GlobalTheory.ModuLR.jS_eq_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:49.419763+00:00
-- url     : https://prove2.me/theorems/78ebf289-07e7-5c35-b5e9-40bfe0e106cf
-- title:
--   Modu LR: j S eq comp
-- statement:
--   The Modu LR construction uses the j S eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart.lean#L71-L73

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_50.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ModuLR
open Filter
open scoped RestrictedProduct
variable (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem GlobalTheory.ModuLR.jS_eq_comp : (jS F S : SPart F S × OPart F S → Af F) =
    RestrictedProduct.inclusion _ _ (cofinite_le_principal_compl F S) ∘ jSP F S := by sorry
