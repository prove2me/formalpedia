-- Prove2me | Theorems.hex_7f.hex_6d.Thm_UpperTheory_Ram_image_mem_of_fixed_iod
-- name    : UpperTheory.Ram.image_mem_of_fixed_iod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:32:16.506929+00:00
-- url     : https://prove2.me/theorems/7f6d7622-6e43-4052-a344-99058c9e0e77
-- title:
--   Ram: image mem of fixed iod
-- statement:
--   The Ram construction uses the image mem of fixed iod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/FixedIod.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/FixedIod.lean#L10-L15

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_20.hex_cf.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FixedIod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open UpperTheory UpperTheory.Ram

theorem UpperTheory.Ram.image_mem_of_fixed_iod {R : Ranks} (H : Host R) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (J : H.E →+* Ω) (M : Subfield Ω)
    (hM : ∀ y : Ω, y ^ (H.QS * H.q) = 1 → y ∈ M) (x : H.E) (hx : H.sigmaOf R.toFrame.iod x = x) : J x ∈ M := by sorry
