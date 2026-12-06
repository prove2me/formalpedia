-- Prove2me | Theorems.hex_88.hex_5b.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_cnt_zero
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.cnt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:22:24.137929+00:00
-- url     : https://prove2.me/theorems/885b7d2c-20b9-517e-897e-5f8d49e723ab
-- title:
--   Mch: cnt zero
-- statement:
--   The Mch construction uses the cnt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L36-L44

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_03.hex_a1.Thm_GlobalTheory_Mem_RayData_cnt_zero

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
variable {l m j : ℕ} {α : GL (Fin m) (Cv v)} {ι : Type} {R : Finset ι}
  {ρ : ι → GL (Fin m) (Cv v)}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.cnt_zero {p : 𝒪} (hα : Hk 𝒪 p j α) (hR : Reps 𝒪 α R ρ) {y : Matrix (Fin l) (Fin m) (Cv v)}
    (hy : ¬ IntM 𝒪 (algebraMap 𝒪 (Cv v) p • y)) :
    Nat.card {γ // γ ∈ R ∧ IntM 𝒪 (y * (ρ γ).1)} = 0 := by sorry
