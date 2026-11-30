-- Prove2me | Theorems.hex_81.hex_ac.Thm_GlobalTheory_CoefficientSpanFinite_finiteDimensional_span_coefficients
-- name    : GlobalTheory.CoefficientSpanFinite.finiteDimensional_span_coefficients
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:48:53.184284+00:00
-- url     : https://prove2.me/theorems/81accb26-cc68-5839-964a-31d8d6bb7d7b
-- title:
--   Coefficient Span Finite: finite Dimensional span coefficients
-- statement:
--   The Coefficient Span Finite construction uses the finite Dimensional span coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalSpanCoefficients.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalSpanCoefficients.lean#L7-L19

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_8b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalSpanCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientSpanFinite

theorem GlobalTheory.CoefficientSpanFinite.finiteDimensional_span_coefficients {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) :
    FiniteDimensional ℂ ↥(GlobalTheory.Published.AutFin.coeffSpan ρ) := by sorry
