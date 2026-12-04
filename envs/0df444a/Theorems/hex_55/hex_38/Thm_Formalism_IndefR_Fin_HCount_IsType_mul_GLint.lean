-- Prove2me | Theorems.hex_55.hex_38.Thm_Formalism_IndefR_Fin_HCount_IsType_mul_GLint
-- name    : Formalism.IndefR.Fin.HCount.IsType.mul_GLint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:29.603556+00:00
-- url     : https://prove2.me/theorems/553859f7-b7f2-5e91-bb2d-92b68d8647ed
-- title:
--   Is Type: mul GLint
-- statement:
--   The Is Type construction uses the mul GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L398-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L398-L412

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]

theorem Formalism.IndefR.Fin.HCount.IsType.mul_GLint {ϖ : O} {n : Type} [Fintype n] [DecidableEq n] {e : ℕ} {γ : GL n L} (hγ : IsType O ϖ e γ)
    {k₁ k₂ : GL n L} (h₁ : k₁ ∈ Formalism.UG.GLint n O) (h₂ : k₂ ∈ Formalism.UG.GLint n O) : IsType O ϖ e (k₁ * γ * k₂) := by sorry
