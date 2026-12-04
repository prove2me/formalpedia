-- Prove2me | Theorems.hex_8a.hex_ae.Thm_PositivityTheory_ThKH_Locrep_exists_small_lattices
-- name    : PositivityTheory.ThKH.Locrep.exists_small_lattices
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:56:39.475854+00:00
-- url     : https://prove2.me/theorems/8aaee189-8518-5e5b-b729-ed08a14892fd
-- title:
--   Locrep: exists small lattices
-- statement:
--   The Locrep construction uses the exists small lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L18-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean#L18-L90

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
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
variable (E)

theorem PositivityTheory.ThKH.Locrep.exists_small_lattices (v : Pl F) :
    ∃ Λ : ℕ → AddSubgroup (AE F E), Antitone Λ ∧ (∀ n, ∀ z ∈ Λ n, ∀ z' ∈ Λ n, z * z' ∈ Λ n) ∧
      (∀ V ∈ 𝓝 (0 : AE F E), ∃ n, (Λ n : Set (AE F E)) ⊆ V) ∧ (∀ n, ∀ z ∈ Λ n, At (evFin F v) z) ∧
      ∀ n, ∃ V ∈ 𝓝 (0 : AE F E), ∀ z ∈ V, At (evFin F v) z → z ∈ Λ n := by sorry
