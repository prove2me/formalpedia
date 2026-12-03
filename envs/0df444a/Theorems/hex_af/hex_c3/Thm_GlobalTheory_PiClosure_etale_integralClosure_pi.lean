-- Prove2me | Theorems.hex_af.hex_c3.Thm_GlobalTheory_PiClosure_etale_integralClosure_pi
-- name    : GlobalTheory.PiClosure.etale_integralClosure_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:43:26.036616+00:00
-- url     : https://prove2.me/theorems/afc331d0-42c6-5893-af46-e0ff830c8d77
-- title:
--   Pi Closure: etale integral Closure pi
-- statement:
--   The Pi Closure construction uses the etale integral Closure pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosurePiOfEtale.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosurePiOfEtale.lean#L27-L32

import Mathlib
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureOfIsArtinianRing
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosurePiOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiClosure

theorem GlobalTheory.PiClosure.etale_integralClosure_pi : ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (E : ι → Type) [∀ i, CommRing (E i)]
    [∀ i, Algebra R (E i)], (∀ i, Algebra.Etale R (integralClosure R (E i))) →
    Algebra.Etale R (integralClosure R (∀ i, E i)) := by sorry
