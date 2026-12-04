-- Prove2me | Theorems.hex_6a.hex_70.Thm_GlobalTheory_HodgeCoh_pushRestrict_app
-- name    : GlobalTheory.HodgeCoh.pushRestrict_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:09:38.85086+00:00
-- url     : https://prove2.me/theorems/6a7083c3-7bee-52fd-b9a3-7a1229ced8f2
-- title:
--   Hodge Coh: push Restrict app
-- statement:
--   The Hodge Coh construction uses the push Restrict app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L198-L204

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem GlobalTheory.HodgeCoh.pushRestrict_app {k : Type} [CommRing k] {X X' : Scheme.{0}} (s' : X' ⟶ Sp k)
    (f : X' ⟶ X) (V : X.Opens) (j : ℕ) (U : X.Opens)
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (w : Γ((Scheme.Modules.pushforward f).obj (Omega s' j), U)) :
    (pushRestrict s' f V j).app U w = (Omega ((f ⁻¹ᵁ V).ι ≫ s') j).presheaf.map (homOfLE hle).op
      ((omegaPull (f := (f ⁻¹ᵁ V).ι) (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl j).app (f ⁻¹ᵁ U) w) := by sorry
