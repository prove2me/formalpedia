-- Prove2me | Theorems.hex_83.hex_2a.Thm_Formalism_IndefR_Fin_HCount_dvd_of_residue_eq_zero
-- name    : Formalism.IndefR.Fin.HCount.dvd_of_residue_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:58.054866+00:00
-- url     : https://prove2.me/theorems/832a715a-74fe-517f-ad4d-8de50911ca77
-- title:
--   HCount: dvd of residue eq zero
-- statement:
--   The HCount construction uses the dvd of residue eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L127-L129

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

theorem Formalism.IndefR.Fin.HCount.dvd_of_residue_eq_zero {ϖ : O} (hϖ : Irreducible ϖ) {x : O} (hx : IsLocalRing.residue O x = 0) : ϖ ∣ x := by sorry
