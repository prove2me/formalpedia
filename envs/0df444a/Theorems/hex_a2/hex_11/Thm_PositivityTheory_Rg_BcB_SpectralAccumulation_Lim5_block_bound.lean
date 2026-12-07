-- Prove2me | Theorems.hex_a2.hex_11.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_block_bound
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.block_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:44:59.289542+00:00
-- url     : https://prove2.me/theorems/a211c75a-8edb-4fea-9cb5-18d55e6749d6
-- title:
--   Lim5: block bound
-- statement:
--   The Lim5 construction uses the block bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/Bounds.lean#L74-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/Bounds.lean#L74-L96

import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_88.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_Bounds
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum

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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.block_bound {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {V : Submodule ℂ (Sm E (r + s))} {V₁ : Submodule ℂ (Sm E r)}
    {V₂ : Submodule ℂ (Sm E s)} {z₁ z₂ : ℂ} {R C₁ C₂ : ℝ} (hV : IsDiscrete V) (hV₁ : IsDiscrete V₁)
    (hV₂ : IsDiscrete V₂) (hemb : Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂))) (hR : InfBdd R V)
    (hC₁ : ∀ (U : Submodule ℂ (Sm E r)) (m : (E →+* ℂ) → Multiset ℂ), IsDiscrete U →
      (∀ τ, HasInfCharGL U τ (m τ)) → ‖∑ τ, (m τ).sum‖ ≤ C₁)
    (hC₂ : ∀ (U : Submodule ℂ (Sm E s)) (m : (E →+* ℂ) → Multiset ℂ), IsDiscrete U →
      (∀ τ, HasInfCharGL U τ (m τ)) → ‖∑ τ, (m τ).sum‖ ≤ C₂) :
    ‖z₁ - (s : ℂ) / 2‖ ≤ R + |C₁| ∧ ‖z₂ + (r : ℂ) / 2‖ ≤ R + |C₂| ∧
      InfBdd (2 * R + |C₁|) V₁ ∧ InfBdd (2 * R + |C₂|) V₂ := by sorry
