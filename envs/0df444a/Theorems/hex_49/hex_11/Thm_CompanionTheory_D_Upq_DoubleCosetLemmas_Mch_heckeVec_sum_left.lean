-- Prove2me | Theorems.hex_49.hex_11.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_heckeVec_sum_left
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.heckeVec_sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:21:48.972371+00:00
-- url     : https://prove2.me/theorems/49119fb5-2bd4-5a34-9902-008a516c90a6
-- title:
--   Mch: hecke Vec sum left
-- statement:
--   The Mch construction uses the hecke Vec sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L60-L70

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.heckeVec_sum_left {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V] {J : Subgroup G}
    (hJ : IsCommensurated J) (ρ : Representation ℂ G V) (s : Finset ι) (a : ι → ℂ)
    (f : ι → G → ℂ) (hf : ∀ i, f i ∈ Hecke ℂ J) (x : V) :
    heckeVec ρ J (∑ i ∈ s, a i • f i) x = ∑ i ∈ s, a i • heckeVec ρ J (f i) x := by sorry
