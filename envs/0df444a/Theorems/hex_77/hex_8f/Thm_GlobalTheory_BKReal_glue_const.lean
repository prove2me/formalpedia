-- Prove2me | Theorems.hex_77.hex_8f.Thm_GlobalTheory_BKReal_glue_const
-- name    : GlobalTheory.BKReal.glue_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:53:52.637598+00:00
-- url     : https://prove2.me/theorems/778f58d5-e783-5780-805f-c577694ce603
-- title:
--   BKReal: glue const
-- statement:
--   The BKReal construction uses the glue const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsGenIsUnitSub.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsGenIsUnitSub.lean#L63-L64

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {O B R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Algebra O R]
  {a : ℕ} [NeZero a] (c : (ZMod a → O) →ₐ[O] R) (f : B →ₐ[O] R)

theorem GlobalTheory.BKReal.glue_const (b : B) : glue c f (fun _ => b) = f b := by sorry
