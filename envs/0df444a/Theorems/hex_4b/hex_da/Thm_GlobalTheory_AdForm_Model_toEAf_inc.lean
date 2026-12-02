-- Prove2me | Theorems.hex_4b.hex_da.Thm_GlobalTheory_AdForm_Model_toEAf_inc
-- name    : GlobalTheory.AdForm.Model.toEAf_inc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:22.31572+00:00
-- url     : https://prove2.me/theorems/4bdaeadd-3bd9-5040-ba42-cee51b9f14e0
-- title:
--   Model: to EAf inc
-- statement:
--   The Model construction uses the to EAf inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L60-L60

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (θ : InfFam D) (V : HSp D) {n : ℕ} (hn : V.rank = n)

theorem GlobalTheory.AdForm.Model.toEAf_inc (e : D.host.E) : toEAf D (incA D e) = inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) e := by sorry
