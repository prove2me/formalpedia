-- Prove2me | Theorems.hex_7f.hex_77.Thm_PositivityTheory_ThKH_Locrep_exists_small_subgroups
-- name    : PositivityTheory.ThKH.Locrep.exists_small_subgroups
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:56:38.895395+00:00
-- url     : https://prove2.me/theorems/7f77fa67-7ea1-52fd-af05-5ef397b671a8
-- title:
--   Locrep: exists small subgroups
-- statement:
--   The Locrep construction uses the exists small subgroups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L92-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L92-L149

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKH.Locrep.exists_small_subgroups (σ : E →ₐ[F] E) {d : ℕ} (W : Spc F E d) (v : Pl F) :
    ∃ K : ℕ → Subgroup (UA σ W.J), Antitone K ∧ (∀ U ∈ 𝓝 (1 : UA σ W.J), ∃ n, (K n : Set (UA σ W.J)) ⊆ U) ∧
      (∀ n, (K n : Set (UA σ W.J)) ⊆ UAt σ W (evFin F v)) ∧
      ∀ n, ∃ U ∈ 𝓝 (1 : UA σ W.J), ∀ h ∈ U, h ∈ UAt σ W (evFin F v) → h ∈ K n := by sorry
