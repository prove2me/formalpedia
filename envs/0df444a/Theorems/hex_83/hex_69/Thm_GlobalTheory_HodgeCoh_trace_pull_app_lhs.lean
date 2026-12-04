-- Prove2me | Theorems.hex_83.hex_69.Thm_GlobalTheory_HodgeCoh_trace_pull_app_lhs
-- name    : GlobalTheory.HodgeCoh.trace_pull_app_lhs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:35.735275+00:00
-- url     : https://prove2.me/theorems/83696b19-4c79-5e93-9a86-49285ba86e56
-- title:
--   Hodge Coh: trace pull app lhs
-- statement:
--   The Hodge Coh construction uses the trace pull app lhs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L206-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L206-L217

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

theorem GlobalTheory.HodgeCoh.trace_pull_app_lhs {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens) (j : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U) (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (omegaTrace hf j ≫ omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j).app U
        (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) = toOm (V.ι ≫ s) j (V.ι ⁻¹ᵁ U)
          (appSec s (V.ι ≫ s) V.ι U (secTrace s s' hU b') •
            formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x) := by sorry
