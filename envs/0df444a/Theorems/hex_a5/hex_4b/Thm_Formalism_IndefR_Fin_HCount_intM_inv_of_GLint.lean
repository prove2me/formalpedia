-- Prove2me | Theorems.hex_a5.hex_4b.Thm_Formalism_IndefR_Fin_HCount_intM_inv_of_GLint
-- name    : Formalism.IndefR.Fin.HCount.intM_inv_of_GLint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:58.438753+00:00
-- url     : https://prove2.me/theorems/a54b9c09-7071-5a38-a29f-2d325edbf700
-- title:
--   HCount: int M inv of GLint
-- statement:
--   The HCount construction uses the int M inv of GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L67-L68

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

theorem Formalism.IndefR.Fin.HCount.intM_inv_of_GLint {n : Type} [Fintype n] [DecidableEq n] {g : GL n L} (hg : g ∈ Formalism.UG.GLint n O) :
    IntM O ((g⁻¹ : GL n L) : Matrix n n L) := by sorry
