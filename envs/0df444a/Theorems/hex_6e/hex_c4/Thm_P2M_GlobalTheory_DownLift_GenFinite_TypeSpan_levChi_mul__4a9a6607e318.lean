-- Prove2me | Theorems.hex_6e.hex_c4.Thm_P2M_GlobalTheory_DownLift_GenFinite_TypeSpan_levChi_mul__4a9a6607e318
-- name    : P2M_GlobalTheory_DownLift_GenFinite_TypeSpan_levChi_mul__4a9a6607e318
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:13:00.627893+00:00
-- url     : https://prove2.me/theorems/6ec4b803-859f-5c0d-a58f-8b0d7908ef36
-- title:
--   P2 M Global Theory Down Lift Gen Finite Type Span lev Chi mul  4a9a6607e318: P2 M Global Theory Down Lift Gen Finite Type Span lev Chi mul  4a9a6607e318
-- statement:
--   The P2 M Global Theory Down Lift Gen Finite Type Span lev Chi mul  4a9a6607e318 construction uses the P2 M Global Theory Down Lift Gen Finite Type Span lev Chi mul  4a9a6607e318 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionMemSpanLevelTypeDifferences.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionMemSpanLevelTypeDifferences.lean#L20-L27

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_92.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanLevelTypeDifferences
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
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.TypeSpan
variable {D : D7} {V W : HSp D}

theorem P2M_GlobalTheory_DownLift_GenFinite_TypeSpan_levChi_mul__4a9a6607e318 {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} {k k' : GA D V}
    (hk : k ∈ levG V β L) (hk' : k' ∈ levG V β L) :
    levChi V β L (k * k') = levChi V β L k * levChi V β L k' := by sorry

alias «GlobalTheory».«DownLift».«GenFinite».«TypeSpan».«levChi_mul'» := P2M_GlobalTheory_DownLift_GenFinite_TypeSpan_levChi_mul__4a9a6607e318
