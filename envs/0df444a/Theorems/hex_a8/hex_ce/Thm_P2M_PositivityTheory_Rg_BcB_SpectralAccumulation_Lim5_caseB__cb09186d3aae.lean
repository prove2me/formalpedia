-- Prove2me | Theorems.hex_a8.hex_ce.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_caseB__cb09186d3aae
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_caseB__cb09186d3aae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:19.781935+00:00
-- url     : https://prove2.me/theorems/a8ce16e8-acd8-52a1-b561-3ac463e218b6
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation Lim5 case B  cb09186d3aae: P2 M Positivity Theory Rg Bc B Spectral Accumulation Lim5 case B  cb09186d3aae
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation Lim5 case B  cb09186d3aae construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation Lim5 case B  cb09186d3aae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/CaseB.lean#L12-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/CaseB.lean#L12-L126

import Definitions.hex_b5.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_ConclSubseq
import Definitions.hex_a4.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_CaseB
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_caseB__cb09186d3aae (hTB : TwBound) (hNE : NodeEmb) (hG : Graft) (hTS : TwShift) (hTr : TrStable) {N : ℕ}
    {K : Subgroup (GL (Fin N) (Af E))} {W : Submodule ℂ (Kinf E N → ℂ)}
    {Ω Ωb : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))} {Θ Θb : ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E)))}
    (hΩb : KTypes E Ωb) (hΘb : Levels E Θb)
    (hBTK : ∀ (r s : ℕ) (h : r + s = N) (V : Submodule ℂ (Sm E (r + s))) (V₁ : Submodule ℂ (Sm E r))
      (V₂ : Submodule ℂ (Sm E s)) (z₁ z₂ : ℂ), IsDiscrete V → IsDiscrete V₁ → IsDiscrete V₂ →
      HasType (h ▸ K) (h ▸ W) V → Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂)) →
      (∃ K' ∈ Θb r, ∃ W' ∈ Ωb r, HasType K' W' V₁) ∧ (∃ K' ∈ Θb s, ∃ W' ∈ Ωb s, HasType K' W' V₂))
    (hIH : ∀ M < N, ∀ W' ∈ Ωb M, ∀ K' ∈ Θb M, Seq M W' K' Ω Θ)
    {R : ℝ} (hRep : RepAll E) {V : ℕ → Submodule ℂ (Sm E N)}
    (hVd : ∀ k, IsDiscrete (V k)) (hVt : ∀ k, HasType K W (V k)) (hVb : ∀ k, InfBdd R (V k))
    (hex : ∀ k, ∃ r, 0 < r ∧ r < N ∧ (ExpV r (V k)).Nonempty)
    (hsmall : ∀ ε > 0, ∀ᶠ k in atTop, ¬ Gap ε (V k)) : Concl Ω Θ V := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«Lim5».«caseB'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_caseB__cb09186d3aae
