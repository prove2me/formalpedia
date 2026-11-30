-- Prove2me | Theorems.hex_ab.hex_cc.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFactFin
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:59.155799+00:00
-- url     : https://prove2.me/theorems/abcceeda-68f2-5e14-97a7-b95a102decf5
-- title:
--   Annihilator Quotient Finite: ord Fact Fin
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Fact Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L242-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L242-L265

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

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactFin :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Finite M] (U : Module.End R M), ∃ N : ℕ, ∀ j, N ≤ j → ∀ I : Ideal R, IsOrdProj I U (U ^ j.factorial) := by sorry
