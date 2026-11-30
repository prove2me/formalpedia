-- Prove2me | Theorems.hex_b8.hex_fa.Thm_GlobalTheory_Ker_LevCong_sq_mul_finPart
-- name    : GlobalTheory.Ker.LevCong.sq_mul_finPart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:19.342307+00:00
-- url     : https://prove2.me/theorems/b8fa85c1-d0ae-50d7-9ddb-8dd7be47839a
-- title:
--   Lev Cong: sq mul fin Part
-- statement:
--   The Lev Cong construction uses the sq mul fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L342-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RowsCongrOfTrivialAtLevel.lean#L342-L359

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevCong
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}
omit [NumberField E]

theorem GlobalTheory.Ker.LevCong.sq_mul_finPart {n : ℕ} {α : Af F} {m : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)}
    {m' : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)}
    (h : (pairA F 0 α ⊗ₜ[F] (1 : E)) • m = (pairA F 0 α ⊗ₜ[F] (1 : E)) • (1 : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)))
    (h' : (pairA F 0 α ⊗ₜ[F] (1 : E)) • m' = (pairA F 0 α ⊗ₜ[F] (1 : E)) • (1 : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)))
    (y y' : Matrix (Fin n) (Fin r) E) (a : Fin r) (k : Fin n) :
    ((α * α) ⊗ₜ[F] (1 : E)) * HatLat.finG F E ((HatLat.fT F 1 y' - m * HatLat.fT F 1 y * m') a k) =
      (α * α) ⊗ₜ[F] (y' k - y k) a := by sorry
