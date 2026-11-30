-- Prove2me | Theorems.hex_8b.hex_cd.Thm_Formalism_L2_Fam_ThC_sqrt_abs_mul_sign_sqrt_abs
-- name    : Formalism.L2.Fam.ThC.sqrt_abs_mul_sign_sqrt_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:38:31.535132+00:00
-- url     : https://prove2.me/theorems/8bcdfb17-072c-5500-b8e3-cd2a5b6e6263
-- title:
--   Th C: sqrt abs mul sign sqrt abs
-- statement:
--   The Th C construction uses the sqrt abs mul sign sqrt abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L138-L142

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) (δ : E) (hδ : star δ = -δ) (hδ0 : δ ≠ 0)

theorem Formalism.L2.Fam.ThC.sqrt_abs_mul_sign_sqrt_abs (l : ℝ) (hl : l ≠ 0) : Real.sqrt |l| * ((if 0 < l then 1 else -1) * Real.sqrt |l|) = l := by sorry
