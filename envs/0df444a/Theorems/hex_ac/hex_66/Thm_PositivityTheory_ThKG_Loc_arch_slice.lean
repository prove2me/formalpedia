-- Prove2me | Theorems.hex_ac.hex_66.Thm_PositivityTheory_ThKG_Loc_arch_slice
-- name    : PositivityTheory.ThKG.Loc.arch_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:46.615756+00:00
-- url     : https://prove2.me/theorems/ac66dc4c-3b27-5dbb-acf5-a465c5beabf0
-- title:
--   Loc: arch slice
-- statement:
--   The Loc construction uses the arch slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/AdmissiblePureTensorSchwartz.lean#L36-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/AdmissiblePureTensorSchwartz.lean#L36-L64

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKG.Loc.arch_slice {φ : ∀ v : Pl F, (κ → Fv F v) → ℂ} (h0 : ∀ v, φ v ≠ 0) (hs : Std φ) (N : Submodule ℂ (SInf F κ)) {g : SInf F κ}
    (h : pure g φ ∈ Submodule.span ℂ {Φ | ∃ f ∈ N, ∃ ψ, Φ = pure f ψ}) : g ∈ N := by sorry
