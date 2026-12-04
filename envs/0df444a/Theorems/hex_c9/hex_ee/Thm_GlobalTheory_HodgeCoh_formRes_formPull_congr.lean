-- Prove2me | Theorems.hex_c9.hex_ee.Thm_GlobalTheory_HodgeCoh_formRes_formPull_congr
-- name    : GlobalTheory.HodgeCoh.formRes_formPull_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:38.308518+00:00
-- url     : https://prove2.me/theorems/c9eec64f-4948-5093-8a42-9e2c89673bda
-- title:
--   Hodge Coh: form Res form Pull congr
-- statement:
--   The Hodge Coh construction uses the form Res form Pull congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L35-L40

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

theorem GlobalTheory.HodgeCoh.formRes_formPull_congr {k : Type} [CommRing k] {X Y : Scheme.{0}} {s : X ⟶ Sp k}
    {t : Y ⟶ Sp k} {m m' : Y ⟶ X} (e : m = m') (hm : m ≫ s = t) (hm' : m' ≫ s = t)
    (U : X.Opens) (h : m' ⁻¹ᵁ U ≤ m ⁻¹ᵁ U) (j : ℕ) (x : OmU s U j) :
    formRes t h j (formPull hm U j x) = formPull hm' U j x := by sorry
