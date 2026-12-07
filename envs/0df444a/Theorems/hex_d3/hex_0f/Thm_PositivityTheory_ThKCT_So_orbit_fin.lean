-- Prove2me | Theorems.hex_d3.hex_0f.Thm_PositivityTheory_ThKCT_So_orbit_fin
-- name    : PositivityTheory.ThKCT.So.orbit_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:54.017485+00:00
-- url     : https://prove2.me/theorems/d30f2c7f-3aec-5bff-bdfd-45d5bb2e19af
-- title:
--   So: orbit fin
-- statement:
--   The So construction uses the orbit fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinDataOf.lean#L75-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinDataOf.lean#L75-L107

import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Definitions.hex_1c.hex_e0.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol
open scoped TensorProduct Classical Matrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKCT.So.orbit_fin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* Module.End ℂ ((κ → AF F) → ℂ)) (Φ : (κ → AF F) → ℂ) (hc : ∀ z, Continuous fun k => ρ k Φ z)
    (hs : ∀ k, ρ k Φ ∈ schA F κ) (P : Submodule ℂ (SInf F κ)) [FiniteDimensional ℂ P] (hP : ∀ k, ρ k Φ ∈ slc P) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => ρ k Φ)) := by sorry
