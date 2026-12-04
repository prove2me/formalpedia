-- Prove2me | Theorems.hex_6a.hex_c5.Thm_Formalism_IndefR_Fin_HCount_prodEquivOfIsCompl_inl
-- name    : Formalism.IndefR.Fin.HCount.prodEquivOfIsCompl_inl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:13.135164+00:00
-- url     : https://prove2.me/theorems/6ac5be0e-cbf5-5211-a170-04824f8ec4d1
-- title:
--   HCount: prod Equiv Of Is Compl inl
-- statement:
--   The HCount construction uses the prod Equiv Of Is Compl inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L131-L134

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

theorem Formalism.IndefR.Fin.HCount.prodEquivOfIsCompl_inl {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W C : Submodule K V)
    (h : IsCompl W C) (y : W) : W.prodEquivOfIsCompl C h (y, 0) = y := by sorry
