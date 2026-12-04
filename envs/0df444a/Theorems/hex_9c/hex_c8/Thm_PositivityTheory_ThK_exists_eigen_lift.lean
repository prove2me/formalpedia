-- Prove2me | Theorems.hex_9c.hex_c8.Thm_PositivityTheory_ThK_exists_eigen_lift
-- name    : PositivityTheory.ThK.exists_eigen_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:47.579985+00:00
-- url     : https://prove2.me/theorems/9cc86769-bd3f-535f-9086-4c5b00aa70e5
-- title:
--   Th K: exists eigen lift
-- statement:
--   The Th K construction uses the exists eigen lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L47-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L47-L91

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.ThK.exists_eigen_lift {K S T : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T] (ω : K →* Module.End ℂ S) (c : K →* ℂˣ) (p : S →ₗ[ℂ] T) (f₀ : S)
    (hU : ∃ U ∈ 𝓝 (1 : K), ∀ k ∈ U, ω k f₀ = f₀ ∧ c k = 1) (hp : ∀ k, p (ω k f₀) = (c k : ℂ) • p f₀) :
    ∃ f, (∀ k, ω k f = (c k : ℂ) • f) ∧ p f = p f₀ := by sorry
