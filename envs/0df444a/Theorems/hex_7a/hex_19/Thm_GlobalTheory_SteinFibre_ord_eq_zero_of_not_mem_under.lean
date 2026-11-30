-- Prove2me | Theorems.hex_7a.hex_19.Thm_GlobalTheory_SteinFibre_ord_eq_zero_of_not_mem_under
-- name    : GlobalTheory.SteinFibre.ord_eq_zero_of_not_mem_under
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:16.051087+00:00
-- url     : https://prove2.me/theorems/7a197434-7d6e-4920-bc45-e6077f1903ae
-- title:
--   Stein Fibre: ord eq zero of not mem under
-- statement:
--   The Stein Fibre construction uses the ord eq zero of not mem under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L33-L45

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.ord_eq_zero_of_not_mem_under {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) (a : Γ(X, ⊤)) (ha : a ∉ under z) :
    Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z = 0 := by sorry
