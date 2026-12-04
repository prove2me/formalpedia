-- Prove2me | Theorems.hex_b0.hex_e0.Thm_Formalism_L2_Fam_ThC_projC_eq
-- name    : Formalism.L2.Fam.ThC.projC_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:36.165775+00:00
-- url     : https://prove2.me/theorems/b0e02b60-9ca8-557c-b240-19ce167053a9
-- title:
--   Th C: proj C eq
-- statement:
--   The Th C construction uses the proj C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L213-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L213-L215

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}

theorem Formalism.L2.Fam.ThC.projC_eq (A : HSp D) (φ : afC D A) (h : φ ∈ cuspC D A) : (projC A φ).1 = φ := by sorry
