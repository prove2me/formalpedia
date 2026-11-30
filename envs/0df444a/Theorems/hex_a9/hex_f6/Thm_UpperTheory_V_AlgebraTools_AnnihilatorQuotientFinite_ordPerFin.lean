-- Prove2me | Theorems.hex_a9.hex_f6.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordPerFin
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordPerFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:02.019699+00:00
-- url     : https://prove2.me/theorems/a9f6801c-682c-5dbb-afd0-976da06ba3fb
-- title:
--   Annihilator Quotient Finite: ord Per Fin
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Per Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L483-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L483-L502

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordPerFin :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Finite M] (U : Module.End R M) (x : M), x ∈ ordPart U ↔ ∃ n : ℕ, (U ^ (n + 1)) x = x := by sorry
