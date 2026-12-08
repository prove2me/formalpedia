-- Prove2me | Theorems.hex_60.hex_05.Thm_GlobalTheory_SeeSaw_ClsDat_Is_toK
-- name    : GlobalTheory.SeeSaw.ClsDat.Is.toK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:25:29.052592+00:00
-- url     : https://prove2.me/theorems/600549ca-0209-5045-996a-e1593d547edd
-- title:
--   Is: to K
-- statement:
--   The Is construction uses the to K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/OnFramesRdApply.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/OnFramesRdApply.lean#L196-L210

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
attribute [instance] ClsK.fin
attribute [instance] ClsT.fin

theorem GlobalTheory.SeeSaw.ClsDat.Is.toK {c : Comm D} {t : Tup c} {A : ClsDat t} {ρ : RealC c} (hA : A.Is ρ) : (A.toK ρ).Is := by sorry
