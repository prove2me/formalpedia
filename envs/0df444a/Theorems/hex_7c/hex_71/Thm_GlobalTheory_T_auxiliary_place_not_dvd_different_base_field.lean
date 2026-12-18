-- Prove2me | Theorems.hex_7c.hex_71.Thm_GlobalTheory_T_auxiliary_place_not_dvd_different_base_field
-- name    : GlobalTheory.T.auxiliary_place_not_dvd_different_base_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:45:47.430611+00:00
-- url     : https://prove2.me/theorems/7c712aed-8ae4-589c-beab-4850cb1b8fa2
-- title:
--   T: auxiliary place not dvd different base field
-- statement:
--   The T construction uses the auxiliary place not dvd different base field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryPlaceNotDvdDifferentBaseFieldStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryPlaceNotDvdDifferentBaseFieldStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryPlaceNotDvdDifferentBaseField
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_0c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryPlaceNotDvdDifferentBaseFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.auxiliary_place_not_dvd_different_base_field : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc), ¬ G.pl.v0.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by sorry
