-- Prove2me | Theorems.hex_d4.hex_2e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_intM_mul_iff
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.intM_mul_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:20.297462+00:00
-- url     : https://prove2.me/theorems/d42ee002-3025-56da-a132-6598ee626e65
-- title:
--   Mch: int M mul iff
-- statement:
--   The Mch construction uses the int M mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchA.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchA.lean#L106-L108

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.intM_mul_iff {n c : ℕ} {g : GL (Fin c) (Cv v)} (h : GInt 𝒪 g)
    (y : Matrix (Fin n) (Fin c) (Cv v)) : IntM 𝒪 (y * g.1) ↔ IntM 𝒪 y := by sorry
