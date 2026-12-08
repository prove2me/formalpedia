-- Prove2me | Theorems.hex_ac.hex_24.Thm_GlobalTheory_SWLagTerms_cT_mul_mul_apply
-- name    : GlobalTheory.SWLagTerms.cT_mul_mul_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:07:23.824349+00:00
-- url     : https://prove2.me/theorems/ac240561-ae8b-5955-b638-e289ac434ec8
-- title:
--   SWLag Terms: c T mul mul apply
-- statement:
--   The SWLag Terms construction uses the c T mul mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L109-L115

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open GlobalTheory GlobalTheory.SWLagTerms
open Matrix Formalism.UG GlobalTheory.LagWitt
variable {D : D7}

theorem GlobalTheory.SWLagTerms.cT_mul_mul_apply {n ι : Type} [Fintype n] (M : Matrix n n D.host.E) (X : Matrix n ι D.host.E) (j k : ι) :
    (cT (D.sp.cm.sig : D.host.E →+* D.host.E) X * M * X) j k = star (fun i => X i j) ⬝ᵥ M *ᵥ (fun i => X i k) := by sorry
