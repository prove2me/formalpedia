-- Prove2me | Theorems.hex_a5.hex_85.Thm_GlobalTheory_CompanionTheory_UnimodularBaseChange_bijective_baseChange
-- name    : GlobalTheory.CompanionTheory.UnimodularBaseChange.bijective_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:48.24985+00:00
-- url     : https://prove2.me/theorems/a5857c64-c343-40b5-a429-c8da805746cb
-- title:
--   Unimodular Base Change: bijective base Change
-- statement:
--   The Unimodular Base Change construction uses the bijective base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RealOfFixedByConjugations.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RealOfFixedByConjugations.lean#L7-L24

import Mathlib
import Definitions.hex_cb.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RealOfFixedByConjugations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnimodularBaseChange

theorem GlobalTheory.CompanionTheory.UnimodularBaseChange.bijective_baseChange :
    ∀ (Z : Type) [CommRing Z] (L : Type) [AddCommGroup L] [Module.Finite ℤ L] [Module.Free ℤ L]
      (B : LinearMap.BilinForm ℤ L), Function.Bijective B →
      Function.Bijective (B.baseChange Z) := by sorry
