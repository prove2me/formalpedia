-- Prove2me | Theorems.hex_ba.hex_34.Thm_GlobalTheory_TameInertiaGen_cob_mem_of_zpow
-- name    : GlobalTheory.TameInertiaGen.cob_mem_of_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:10:59.098763+00:00
-- url     : https://prove2.me/theorems/ba34c539-55b4-4326-bc3e-d1baf975d7f8
-- title:
--   Tame Inertia Gen: cob mem of zpow
-- statement:
--   The Tame Inertia Gen construction uses the cob mem of zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L157-L164

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.TameInertiaGen.cob_mem_of_zpow {A : ValuationSubring Ω} {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) {r y : Ωˣ} {k : ℤ}
    (hr : cob σ r ∈ A.principalUnitGroup) (hy : A.valuation (y : Ω) = A.valuation (r : Ω) ^ k) :
    cob σ y ∈ A.principalUnitGroup := by sorry
