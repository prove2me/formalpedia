-- Prove2me | Theorems.hex_9f.hex_63.Thm_GlobalTheory_DownLift_GenFinite_det_conj_gl
-- name    : GlobalTheory.DownLift.GenFinite.det_conj_gl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:42:34.990083+00:00
-- url     : https://prove2.me/theorems/9f63bdb1-409a-5b16-b0eb-3c98a8c08087
-- title:
--   Gen Finite: det conj gl
-- statement:
--   The Gen Finite construction uses the det conj gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicDetCharacterFunctionConj.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicDetCharacterFunctionConj.lean#L72-L74

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_61.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicDetCharacterFunctionConj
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
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite
variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k]

theorem GlobalTheory.DownLift.GenFinite.det_conj_gl (X g : GL n k) :
    Matrix.GeneralLinearGroup.det (X * g * X⁻¹) = Matrix.GeneralLinearGroup.det g := by sorry
