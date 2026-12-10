-- Prove2me | Theorems.hex_4d.hex_25.Thm_GlobalTheory_LatSign_sum_conj_eq_trace
-- name    : GlobalTheory.LatSign.sum_conj_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:57:08.329973+00:00
-- url     : https://prove2.me/theorems/4d25a2ce-a00c-54fc-8d1c-d5e4e1016688
-- title:
--   Lat Sign: sum conj eq trace
-- statement:
--   The Lat Sign construction uses the sum conj eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L110-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L110-L140

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixesLatticeVacuumPeriodLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatSign
variable {D : D7}
open GlobalTheory.LatVac GlobalTheory.VacSign

theorem GlobalTheory.LatSign.sum_conj_eq_trace (D : D7) (e : D.host.E) :
    ∑ t, (tauE D t e + starRingEnd ℂ (tauE D t e)) = ((Algebra.trace ℚ D.host.E e : ℚ) : ℂ) := by sorry
