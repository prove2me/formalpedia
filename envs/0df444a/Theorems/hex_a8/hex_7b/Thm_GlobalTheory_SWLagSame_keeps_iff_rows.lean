-- Prove2me | Theorems.hex_a8.hex_7b.Thm_GlobalTheory_SWLagSame_keeps_iff_rows
-- name    : GlobalTheory.SWLagSame.keeps_iff_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:12:26.997482+00:00
-- url     : https://prove2.me/theorems/a87b8c9b-ae3c-53c4-bcd8-53f79fd4ba31
-- title:
--   SWLag Same: keeps iff rows
-- statement:
--   The SWLag Same construction uses the keeps iff rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubledLagrangianEqIffSiegelParabolicCoset.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubledLagrangianEqIffSiegelParabolicCoset.lean#L168-L175

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_e8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianEqIffSiegelParabolicCoset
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
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SWLagSame
open GlobalTheory.RawLift GlobalTheory.SWLagTerms GlobalTheory.Doubling
variable {D : D7}

theorem GlobalTheory.SWLagSame.keeps_iff_rows (W : HSp D) (g g' : Matrix (Fin (W.rank + W.rank)) (Fin (W.rank + W.rank)) D.host.E)
    (hg : IsUnit g.det) :
    KeepsDiag finSumFinEquiv (g' * g⁻¹) ↔ ∃ Q, rowD₁ W g' = Q * rowD₁ W g ∧ rowD₂ W g' = Q * rowD₂ W g := by sorry
