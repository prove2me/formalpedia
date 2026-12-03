-- Prove2me | Theorems.hex_6e.hex_05.Thm_GlobalTheory_T_etale_integralClosure_pi_of_etale
-- name    : GlobalTheory.T.etale_integralClosure_pi_of_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:05:18.03651+00:00
-- url     : https://prove2.me/theorems/6e0550bd-3627-5c2e-b193-f4d1c3413c1f
-- title:
--   T: etale integral Closure pi of etale
-- statement:
--   The T construction uses the etale integral Closure pi of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosurePiOfEtaleStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosurePiOfEtaleStatement.lean#L7-L10

import Mathlib
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosurePiOfEtale
import Mathlib
import Definitions.hex_54.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosurePiOfEtaleStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_integralClosure_pi_of_etale : ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (E : ι → Type) [∀ i, CommRing (E i)]
    [∀ i, Algebra R (E i)], (∀ i, Algebra.Etale R (integralClosure R (E i))) →
    Algebra.Etale R (integralClosure R (∀ i, E i)) := by sorry
