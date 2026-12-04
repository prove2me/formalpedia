-- Prove2me | Theorems.hex_6b.hex_43.Thm_GlobalTheory_HodgeCoh_secTrace_restrict
-- name    : GlobalTheory.HodgeCoh.secTrace_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:45.22224+00:00
-- url     : https://prove2.me/theorems/6b43407b-5113-577f-ab9e-1b57c88eff64
-- title:
--   Hodge Coh: sec Trace restrict
-- statement:
--   The Hodge Coh construction uses the sec Trace restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L82-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L82-L131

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

theorem GlobalTheory.HodgeCoh.secTrace_restrict {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (V : X.Opens) {U : X.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ V) (hU' : IsAffineOpen (V.ι ⁻¹ᵁ U))
    (h : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U)) (b' : Sec s' (f ⁻¹ᵁ U)) :
    secTrace (f := f ∣_ V) (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') hU'
        (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') h (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b')) =
      appSec s (V.ι ≫ s) V.ι U (secTrace s s' hU b') := by sorry
