-- Prove2me | Theorems.hex_7a.hex_58.Thm_GlobalTheory_HodgeCoh_formRes_formPull_formPull
-- name    : GlobalTheory.HodgeCoh.formRes_formPull_formPull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:08:42.732153+00:00
-- url     : https://prove2.me/theorems/7a58feb2-04b8-528f-83d7-237d2376590f
-- title:
--   Hodge Coh: form Res form Pull form Pull
-- statement:
--   The Hodge Coh construction uses the form Res form Pull form Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L42-L52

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

theorem GlobalTheory.HodgeCoh.formRes_formPull_formPull {k : Type} [CommRing k] {X Y Z W : Scheme.{0}}
    {s : X ⟶ Sp k} {sZ : Z ⟶ Sp k} {sW : W ⟶ Sp k} {t : Y ⟶ Sp k} {a : Y ⟶ Z} {b : Z ⟶ X}
    {c : Y ⟶ W} {d : W ⟶ X} (e : a ≫ b = c ≫ d) (hb : b ≫ s = sZ) (ha : a ≫ sZ = t)
    (hd : d ≫ s = sW) (hc : c ≫ sW = t) (U : X.Opens) (h : c ⁻¹ᵁ (d ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U))
    (j : ℕ) (x : OmU s U j) :
    formRes t h j (formPull ha (b ⁻¹ᵁ U) j (formPull hb U j x)) =
      formPull hc (d ⁻¹ᵁ U) j (formPull hd U j x) := by sorry
