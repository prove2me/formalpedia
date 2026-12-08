-- Prove2me | Theorems.hex_72.hex_cb.Thm_GlobalTheory_SWLagTerms_exists_unitary_frame
-- name    : GlobalTheory.SWLagTerms.exists_unitary_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:06:32.436819+00:00
-- url     : https://prove2.me/theorems/72cb8b8c-b13e-5898-894b-c03dc22b000a
-- title:
--   SWLag Terms: exists unitary frame
-- statement:
--   The SWLag Terms construction uses the exists unitary frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L174-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalUnitaryDoubledLagrangianFrameWitt.lean#L174-L194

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

theorem GlobalTheory.SWLagTerms.exists_unitary_frame (W : HSp D) (Y : Lag W)
    (C : Matrix (Fin W.rank) (Fin W.rank) D.host.E × Matrix (Fin W.rank) (Fin W.rank) D.host.E) (h : IsLagFrame W Y C) :
    ∃ g : Matrix (Fin W.rank ⊕ Fin W.rank) (Fin W.rank ⊕ Fin W.rank) D.host.E,
      cT (D.sp.cm.sig : D.host.E →+* D.host.E) g * fromBlocks W.gram 0 0 (-W.gram) * g = fromBlocks W.gram 0 0 (-W.gram) ∧
      g * fromRows C.2 C.1 = fromRows 1 1 := by sorry
