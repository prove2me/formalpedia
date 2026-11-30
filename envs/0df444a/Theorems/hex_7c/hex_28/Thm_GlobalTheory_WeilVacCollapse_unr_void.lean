-- Prove2me | Theorems.hex_7c.hex_28.Thm_GlobalTheory_WeilVacCollapse_unr_void
-- name    : GlobalTheory.WeilVacCollapse.unr_void
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:10:26.769344+00:00
-- url     : https://prove2.me/theorems/7c28e20e-67db-573b-802f-356e7920b0f2
-- title:
--   Weil Vac Collapse: unr void
-- statement:
--   The Weil Vac Collapse construction uses the unr void property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/SymplHAddRight.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/SymplHAddRight.lean#L46-L53

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.WeilVacCollapse
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilVacCollapse.unr_void {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) (V W : HSp D)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) {u u' : WA V W} (hu : u ∈ latVWS V W S) (hu' : u' ∈ latVWS V W S)
    (hne : Wl.ψ (symplH V W u u') ≠ 1) (Φ : X.Sch V W)
    (hΦ : ∀ x ∈ latVWS V W S, Heisenberg₂ Wl.ψ V W x (Wl.evS V W Φ) = Wl.evS V W Φ) :
    Φ = 0 ∧ ∀ χ χ' (p : GA D V × GA D W), Wl.om V W χ χ' p Φ = Φ := by sorry
