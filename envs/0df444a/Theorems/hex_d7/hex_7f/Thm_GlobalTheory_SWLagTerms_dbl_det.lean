-- Prove2me | Theorems.hex_d7.hex_7f.Thm_GlobalTheory_SWLagTerms_dbl_det
-- name    : GlobalTheory.SWLagTerms.dbl_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:06:35.689483+00:00
-- url     : https://prove2.me/theorems/d77f504e-a0c6-5492-bd14-8d5196b29898
-- title:
--   SWLag Terms: dbl det
-- statement:
--   The SWLag Terms construction uses the dbl det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L169-L172

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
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

theorem GlobalTheory.SWLagTerms.dbl_det (W : HSp D) : IsUnit (fromBlocks W.gram 0 0 (-W.gram) : Matrix (Fin W.rank ⊕ Fin W.rank) _ D.host.E).det := by sorry
