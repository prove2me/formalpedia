-- Prove2me | Theorems.hex_4b.hex_e1.Thm_PositivityTheory_ThKCT_fourier_uniq
-- name    : PositivityTheory.ThKCT.fourier_uniq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:44.038479+00:00
-- url     : https://prove2.me/theorems/4be189d1-5265-5144-9eb1-496524067aed
-- title:
--   Th KCT: fourier uniq
-- statement:
--   The Th KCT construction uses the fourier uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FourierUniq.lean#L60-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FourierUniq.lean#L60-L104

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalar
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.ThKCT.fourier_uniq {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ} (h : IsStd ψ) (a : (κ → F) → ℂ) (hs : Summable a)
    (h0 : ∀ t : κ → AF F, ∑' y, a y * ψ ((fun i => algebraMap F (AF F) (y i)) ⬝ᵥ t) = 0) (y₀ : κ → F) : a y₀ = 0 := by sorry
