-- Prove2me | Theorems.hex_7b.hex_f7.Thm_GlobalTheory_LatIdem_at_atPlace
-- name    : GlobalTheory.LatIdem.at_atPlace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:48:25.286416+00:00
-- url     : https://prove2.me/theorems/7bf7b167-af68-519d-a38e-5498a3712440
-- title:
--   Lat Idem: at at Place
-- statement:
--   The Lat Idem construction uses the at at Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowIdempotentAdelicLatticeModPrime.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowIdempotentAdelicLatticeModPrime.lean#L59-L61

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_7a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LatIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.EmbChart GlobalTheory.InertSph

theorem GlobalTheory.LatIdem.at_atPlace (v : Pl F) (a : Fv F v) : At (evFin F v) (atPlace v a) := by sorry
