-- Prove2me | Theorems.hex_b9.hex_61.Thm_GlobalTheory_LvT_StartTie_up_match
-- name    : GlobalTheory.LvT.StartTie.up_match
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:58:06.028696+00:00
-- url     : https://prove2.me/theorems/b9618859-2be5-5822-a244-c047c5a10bcc
-- title:
--   Start Tie: up match
-- statement:
--   The Start Tie construction uses the up match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L54-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L54-L97

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {S}
variable {S' : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {A' : TDat S' ST} {T : ℕ}

theorem GlobalTheory.LvT.StartTie.up_match (hf : S.Free) (hA : A.Ok T) (hT : A.Tied T) (hA' : A'.Ok T) (hT' : A'.Tied T) (P : ST)
    (s : ∀ c, Finset (A.lv P c)) (hs : ∀ c x, x ∈ s c ↔ A.fv P c x = 1)
    (c' : S'.Cl) (s' : Finset (A'.lv P c')) (hs' : ∀ x, x ∈ s' ↔ A'.fv P c' x = 1)
    (φ : S.Cl → Fr emb σ n → ℂ) (φ' : S'.Cl → Fr emb σ n → ℂ) (b : S.β) (d : S.D b)
    (hN : A.N b d = A'.N c'.1 (S'.rep c')) (hF : A.f b d P = A'.f c'.1 (S'.rep c') P)
    (hup : ∀ x ∈ A.N b d, A.f b d P x = 1 →
      valAt S' emb σ φ' c'.1 (A'.up c'.1 (S'.rep c') P x) = valAt S emb σ φ b (A.up b d P x)) :
    valAt S emb σ (fun c => ∑ x ∈ s c, valAt S emb σ φ c.1 (A.upPt P c x)) b d =
      ∑ x ∈ s', valAt S' emb σ φ' c'.1 (A'.upPt P c' x) := by sorry
