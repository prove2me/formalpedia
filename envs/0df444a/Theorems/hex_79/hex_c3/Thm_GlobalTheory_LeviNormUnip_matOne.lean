-- Prove2me | Theorems.hex_79.hex_c3.Thm_GlobalTheory_LeviNormUnip_matOne
-- name    : GlobalTheory.LeviNormUnip.matOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:05:02.914657+00:00
-- url     : https://prove2.me/theorems/79c38123-1600-5baf-92bc-4e09a43e2f2f
-- title:
--   Levi Norm Unip: mat One
-- statement:
--   The Levi Norm Unip construction uses the mat One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotent.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotent.lean#L15-L16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_72.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviNormUnip

theorem GlobalTheory.LeviNormUnip.matOne {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} : mat (1 : UA σ J) = 1 := by sorry
