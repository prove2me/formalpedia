-- Prove2me | Theorems.hex_c4.hex_5c.Thm_AnalyticReference_An_pshOn_of_local
-- name    : AnalyticReference.An.pshOn_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:33.785291+00:00
-- url     : https://prove2.me/theorems/c45c13f8-4f2e-57d2-85a4-499ae5d8e4f6
-- title:
--   An: psh On of local
-- statement:
--   The An construction uses the psh On of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/SmoothOnOfTame.lean#L189-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/SmoothOnOfTame.lean#L189-L222

import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
variable {n : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas n X} {L : LocPot X} {s : X → X → ℂ} {U : X → Set X} {ph : X → ℝ}

theorem AnalyticReference.An.pshOn_of_local {V : Set X} (P : LocPot X)
    (hP : ∀ x z, z ∈ P.U x → ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ ∃ G : X → ℂ, A.HoloOn W G ∧
      ∀ w ∈ W ∩ P.U x ∩ P.U z, P.φ x w - P.φ z w = (G w).re)
    (h : ∀ z ∈ V, ∃ ψ : OpenPartialHomeomorph X (Fin n → ℂ), IsCompatChart A ψ ∧ z ∈ ψ.source ∧ ψ z = 0 ∧
      PshAt0 fun t => P.φ z (ψ.symm t)) : IsPshOn A V P := by sorry
