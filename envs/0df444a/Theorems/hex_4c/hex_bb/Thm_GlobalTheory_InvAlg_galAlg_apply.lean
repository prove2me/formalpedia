-- Prove2me | Theorems.hex_4c.hex_bb.Thm_GlobalTheory_InvAlg_galAlg_apply
-- name    : GlobalTheory.InvAlg.galAlg_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:57:03.023468+00:00
-- url     : https://prove2.me/theorems/4cbb49e2-6d44-5912-8372-f76c039cbc4c
-- title:
--   Inv Alg: gal Alg apply
-- statement:
--   The Inv Alg construction uses the gal Alg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L62-L63

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem GlobalTheory.InvAlg.galAlg_apply {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    (σ : GlobalTheory.Mum.Gal (algebraMap R R')) (x : R') : galAlg σ x = σ.1 x := by sorry

attribute [defeq] GlobalTheory.InvAlg.galAlg_apply
