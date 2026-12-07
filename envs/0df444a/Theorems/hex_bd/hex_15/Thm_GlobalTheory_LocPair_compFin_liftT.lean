-- Prove2me | Theorems.hex_bd.hex_15.Thm_GlobalTheory_LocPair_compFin_liftT
-- name    : GlobalTheory.LocPair.compFin_liftT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:53.127208+00:00
-- url     : https://prove2.me/theorems/bd152354-9ed4-5c9f-a5f0-f4adc97a04de
-- title:
--   Loc Pair: comp Fin lift T
-- statement:
--   The Loc Pair construction uses the comp Fin lift T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientIdeleScaling.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientIdeleScaling.lean#L30-L36

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LocPair.compFin_liftT (v : Pl F) (t : Fv F v ⊗[F] E) : compFin F E v (GlobalTheory.VanishLoc.liftT v t) = t := by sorry
