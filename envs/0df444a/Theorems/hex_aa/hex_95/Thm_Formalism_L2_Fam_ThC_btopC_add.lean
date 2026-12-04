-- Prove2me | Theorems.hex_aa.hex_95.Thm_Formalism_L2_Fam_ThC_btopC_add
-- name    : Formalism.L2.Fam.ThC.btopC_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:08.330055+00:00
-- url     : https://prove2.me/theorems/aa953fa1-ee8a-50b9-a1b1-b57237e0bdc0
-- title:
--   Th C: btop C add
-- statement:
--   The Th C construction uses the btop C add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L152-L159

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

theorem Formalism.L2.Fam.ThC.btopC_add (G : FormGaps D) (hI : TopInt D) (petF : HSp D → ℝ) (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V)
    (φ φ' : afC D A) (F : cuspC D B) : btopC petF A B ι (φ + φ') F = btopC petF A B ι φ F + btopC petF A B ι φ' F := by sorry
