-- Prove2me | Theorems.hex_5c.hex_88.Thm_GlobalTheory_AdSpan_ConjHol_ToLie_conj_mem_sgn
-- name    : GlobalTheory.AdSpan.ConjHol.ToLie.conj_mem_sgn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:37.955276+00:00
-- url     : https://prove2.me/theorems/5c888afb-0830-50e3-a536-5cc73070aed1
-- title:
--   To Lie: conj mem sgn
-- statement:
--   The To Lie construction uses the conj mem sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjFrameToRealLieAlgebraSpec.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjFrameToRealLieAlgebraSpec.lean#L14-L23

import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_93.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ConjHol GlobalTheory.AdSpan.ConjHol.ToLie

theorem GlobalTheory.AdSpan.ConjHol.ToLie.conj_mem_sgn {n : ℕ} (d : Fin n → ℂ) (hd : ∀ a, star (d a) = d a)
    (A : Matrix (Fin n) (Fin n) ℂ) (h : Aᴴ * diagonal d + diagonal d * A = 0) :
    (A.map (starRingEnd ℂ))ᴴ * diagonal d + diagonal d * A.map (starRingEnd ℂ) = 0 := by sorry
