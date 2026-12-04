-- Prove2me | Theorems.hex_91.hex_6a.Thm_GlobalTheory_ChiGrid_StairConj_conj_AA_and_stA
-- name    : GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:48:19.124151+00:00
-- url     : https://prove2.me/theorems/916ac693-c8dc-5818-8f70-471230a500b5
-- title:
--   Stair Conj: conj AA and st A
-- statement:
--   The Stair Conj construction uses the conj AA and st A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMulInvIff.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMulInvIff.lean#L44-L62

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.StairConj

theorem GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA : ∀ (D : D7), (D.host.AA ≠ 0 ∧ ∀ x, x ∈ D.host.AAbar ↔ star x ∈ D.host.AA) ∧ ∀ (T : Type) (L : LevCh D T) (P : Places L) (sc : Consts), P.stA sc ≠ 0 ∧ ∀ x, x ∈ P.stAbar sc ↔ star x ∈ P.stA sc := by sorry
