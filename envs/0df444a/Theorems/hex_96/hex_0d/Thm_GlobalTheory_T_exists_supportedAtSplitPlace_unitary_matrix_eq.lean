-- Prove2me | Theorems.hex_96.hex_0d.Thm_GlobalTheory_T_exists_supportedAtSplitPlace_unitary_matrix_eq
-- name    : GlobalTheory.T.exists_supportedAtSplitPlace_unitary_matrix_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:17.670051+00:00
-- url     : https://prove2.me/theorems/960d61a2-47d7-566b-b771-ced3dd05c956
-- title:
--   T: exists supported At Split Place unitary matrix eq
-- statement:
--   The T construction uses the exists supported At Split Place unitary matrix eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSupportedAtSplitPlaceUnitaryMatrixEqStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSupportedAtSplitPlaceUnitaryMatrixEqStatement.lean#L14-L15

import Mathlib
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedAtSplitPlaceUnitaryMatrixEq
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_52.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedAtSplitPlaceUnitaryMatrixEqStatement
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_supportedAtSplitPlace_unitary_matrix_eq : ∀ (D : D7) (V : HSp D) (v : FinPl D) (φ : SplitProj D v) (e : Formalism.L2.Theta.AE D), IsIdemOf φ e → ∀ (B g : GL (Fin V.rank) (Fv D.host.F v)), ∃ h : GA D V, Formalism.L2.Theta.SuppAt e V h ∧ grpCo φ V B h = g := by sorry
