-- Prove2me | Theorems.hex_bd.hex_e5.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_Tj_count
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.Tj_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:53.543966+00:00
-- url     : https://prove2.me/theorems/bde5923d-d514-5af2-af29-78745765f9a7
-- title:
--   Mch: Tj count
-- statement:
--   The Mch construction uses the Tj count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchA.lean#L155-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/MatchA.lean#L155-L194

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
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
open Classical

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.Tj_count {X : Type} {m j : ℕ} (hj : j ≤ m) {p : 𝒪} (hp : IsUnifV K v (p : Cv v))
    (h0 : (p : Cv v) ≠ 0) : ∃ R : Finset (GL (Fin m) (Cv v) ⧸ KGL v m),
      Reps 𝒪 (tor h0 fun i : Fin m => if (i : ℕ) < j then 1 else 0) R Quotient.out ∧
      ∀ (s : ℝ) (ρ : Representation ℂ (GL (Fin m) (Cv v)) (X → ℂ)) (Φ : X → ℂ) (y : X)
        (Q : GL (Fin m) (Cv v) → Prop), (∀ g, ρ g Φ y = wt s g * if Q g then 1 else 0) →
        heckeVec ρ (KGL v m) (Tj ℂ m (Ov K v) p j) Φ y =
          ((((qV K v : ℝ)⁻¹ ^ j) ^ s : ℝ) : ℂ) * Nat.card {γ // γ ∈ R ∧ Q γ.out} := by sorry
