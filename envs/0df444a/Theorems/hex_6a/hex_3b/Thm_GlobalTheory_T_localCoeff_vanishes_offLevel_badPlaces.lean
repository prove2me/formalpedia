-- Prove2me | Theorems.hex_6a.hex_3b.Thm_GlobalTheory_T_localCoeff_vanishes_offLevel_badPlaces
-- name    : GlobalTheory.T.localCoeff_vanishes_offLevel_badPlaces
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:21:11.101478+00:00
-- url     : https://prove2.me/theorems/6a3bae65-1c25-553e-b787-fc289afbffe0
-- title:
--   T: local Coeff vanishes off Level bad Places
-- statement:
--   The T construction uses the local Coeff vanishes off Level bad Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCoeffVanishesOffLevelBadPlacesStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCoeffVanishesOffLevelBadPlacesStatement.lean#L14-L15

import Mathlib
import Definitions.hex_f0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCoeffVanishesOffLevelBadPlaces
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCoeffVanishesOffLevelBadPlacesStatement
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
open GlobalTheory.RawLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localCoeff_vanishes_offLevel_badPlaces : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i t, BadSupp R i t := by sorry
