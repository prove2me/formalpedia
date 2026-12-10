-- Prove2me | Theorems.hex_a2.hex_2b.Thm_GlobalTheory_SeeSaw_cI_step
-- name    : GlobalTheory.SeeSaw.cI_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:22:33.459347+00:00
-- url     : https://prove2.me/theorems/a22bf3c0-7dd4-5e35-ab09-e9d6a5434fcf
-- title:
--   See Saw: c I step
-- statement:
--   The See Saw construction uses the c I step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LineLatAt.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LineLatAt.lean#L104-L110

import Mathlib
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BaseMatrixGlApply
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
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
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7} {u : D.what₂.Word}
variable {a : XPart D u}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  {o : OffX a k ι} {b : YPart a}

theorem GlobalTheory.SeeSaw.cI_step (D : D7) {j : ℕ} (h : j + 1 + 1 ≤ D.R.m) :
    FractionalIdeal.spanSingleton _ D.host.xi0 * cI D j = D.host.AA * D.host.AAbar⁻¹ * cI D (j + 1 + 1) := by sorry
