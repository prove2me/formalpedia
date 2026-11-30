-- Prove2me | Theorems.hex_9c.hex_cf.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFactor
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:56.067201+00:00
-- url     : https://prove2.me/theorems/9ccf7163-46f6-413b-9140-5cc8d4685ced
-- title:
--   Annihilator Quotient Finite: ord Factor
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L393-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L393-L409

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactor :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {U : Module.End R M}, Set.BijOn U (ordPart U) (ordPart U) → ∀ (V W : Module.End R M) (_ : Commute V W) (_ : U = V * W) (h : Commute V U), Function.Bijective (ordEnd V h) := by sorry
