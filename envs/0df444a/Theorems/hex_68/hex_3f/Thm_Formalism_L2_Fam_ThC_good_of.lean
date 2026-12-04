-- Prove2me | Theorems.hex_68.hex_3f.Thm_Formalism_L2_Fam_ThC_good_of
-- name    : Formalism.L2.Fam.ThC.good_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:30:59.093561+00:00
-- url     : https://prove2.me/theorems/683f62af-da1e-5d74-9484-2c4967649a51
-- title:
--   Th C: good of
-- statement:
--   The Th C construction uses the good of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCN.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCN.lean#L106-L111

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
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
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesDat A B ι)
variable {d}

theorem Formalism.L2.Fam.ThC.good_of {n : GA D B} (T : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) (h1 : HMul.hMul (mt B n) (eA d) = HMul.hMul (eA d) T)
    (h2 : UTri T) (h3 : ∀ x, Perp d x → ∃ a, (mt B n).mulVec (ratV x) = ratV x + (eA d).mulVec a) : Good d n ∧ tM d n = T := by sorry
