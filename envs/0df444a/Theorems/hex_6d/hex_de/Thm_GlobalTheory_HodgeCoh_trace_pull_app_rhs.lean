-- Prove2me | Theorems.hex_6d.hex_de.Thm_GlobalTheory_HodgeCoh_trace_pull_app_rhs
-- name    : GlobalTheory.HodgeCoh.trace_pull_app_rhs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:35.741653+00:00
-- url     : https://prove2.me/theorems/6dde126f-2fb0-51cd-a1a5-da45cbb66022
-- title:
--   Hodge Coh: trace pull app rhs
-- statement:
--   The Hodge Coh construction uses the trace pull app rhs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L239-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L239-L254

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

theorem GlobalTheory.HodgeCoh.trace_pull_app_rhs {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) {U : X.Opens}
    (hU' : IsAffineOpen (V.ι ⁻¹ᵁ U))
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (omegaTrace hg j)).app U
        (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) = toOm (V.ι ≫ s) j (V.ι ⁻¹ᵁ U)
          (secTrace (f := f ∣_ V) (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') hU'
            (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') hle
              (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b')) •
            formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x) := by sorry
