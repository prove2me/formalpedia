-- Prove2me | Theorems.hex_b0.hex_2f.Thm_GlobalTheory_ArchSch_darbouxLift_mul_eq_zero
-- name    : GlobalTheory.ArchSch.darbouxLift_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:55.3895+00:00
-- url     : https://prove2.me/theorems/b02fde73-2fd8-58e0-943c-cb73de741037
-- title:
--   Arch Sch: darboux Lift mul eq zero
-- statement:
--   The Arch Sch construction uses the darboux Lift mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxLiftMulEqZero.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxLiftMulEqZero.lean#L23-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxLiftMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch

theorem GlobalTheory.ArchSch.darbouxLift_mul_eq_zero (F : Type) [Field F] [NumberField F] (u : AF F) (hu : evI F u = 0)
    (ξ : mixedEmbedding.mixedSpace F) : u * liftA F ξ = 0 := by sorry
