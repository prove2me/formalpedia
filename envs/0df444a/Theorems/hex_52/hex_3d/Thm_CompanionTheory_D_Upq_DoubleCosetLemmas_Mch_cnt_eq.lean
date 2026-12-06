-- Prove2me | Theorems.hex_52.hex_3d.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_cnt_eq
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.cnt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:21:26.568228+00:00
-- url     : https://prove2.me/theorems/523d5ddd-f882-5736-8a87-7b70dd667b33
-- title:
--   Mch: cnt eq
-- statement:
--   The Mch construction uses the cnt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchB.lean#L46-L56

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.cnt_eq {p : 𝒪} (hp : Irreducible p) (hj : j ≤ m) (hα : Hk 𝒪 p j α) (hR : Reps 𝒪 α R ρ)
    {y : Matrix (Fin l) (Fin m) (Cv v)} {w : Matrix (Fin l) (Fin m) (IsLocalRing.ResidueField 𝒪)}
    (hy : IntM 𝒪 (y - yw (Cv v) p w)) :
    Nat.card {γ // γ ∈ R ∧ IntM 𝒪 (y * (ρ γ).1)} = nKer j w := by sorry
