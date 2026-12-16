-- Prove2me | Theorems.hex_95.hex_cd.Thm_GlobalTheory_SeeSaw_LiftModel_cols_odd_even
-- name    : GlobalTheory.SeeSaw.LiftModel.cols_odd_even
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:04:17.259952+00:00
-- url     : https://prove2.me/theorems/95cdbdc9-244e-5194-ba9c-7615cbb8f914
-- title:
--   Lift Model: cols odd even
-- statement:
--   The Lift Model construction uses the cols odd even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotLineLatAtZero.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotLineLatAtZero.lean#L100-L113

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotLineLatAtZero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftModel
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.SeeSaw.LiftModel.cols_odd_even (hP : FactPrincipalDatum) {j σ : ℕ} (h : j + 2 * (σ + 1) + 2 = D.R.m) :
    (∀ i, i < σ → D.host.AA⁻¹ * bI D j (σ + 1) i = D.host.AA * bI D (j + 1 + 1) σ i) ∧
      D.host.AA⁻¹ * bI D j (σ + 1) σ = D.host.AA * cI D (j + 1 + 1) := by sorry
