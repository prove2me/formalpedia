-- Prove2me | Theorems.hex_74.hex_05.Thm_GlobalTheory_AdeleZ_adeleAlgHom_surjective
-- name    : GlobalTheory.AdeleZ.adeleAlgHom_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:06.565409+00:00
-- url     : https://prove2.me/theorems/74052464-da2a-4bec-96d7-7e08374cf659
-- title:
--   Adele Z: adele Alg Hom surjective
-- statement:
--   The Adele Z construction uses the adele Alg Hom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousFiniteAdeleEquivRatInt.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousFiniteAdeleEquivRatInt.lean#L78-L94

import Mathlib
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleZ
open Rat.HeightOneSpectrum GlobalTheory.NormLevelCompare
attribute [local instance] GlobalTheory.AdeleZ._p2m_local_instance_6ac84f3d66_12
variable (e : ∀ w : HeightOneSpectrum ℤ, (primeCorr w).adicCompletion ℚ ≃A[ℚ] w.adicCompletion ℚ)
  (he : ∀ w x, e w x ∈ w.adicCompletionIntegers ℚ ↔ x ∈ (primeCorr w).adicCompletionIntegers ℚ)

theorem GlobalTheory.AdeleZ.adeleAlgHom_surjective : Function.Surjective (adeleAlgHom e he) := by sorry
