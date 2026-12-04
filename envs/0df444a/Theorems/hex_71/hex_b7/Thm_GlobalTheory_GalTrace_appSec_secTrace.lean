-- Prove2me | Theorems.hex_71.hex_b7.Thm_GlobalTheory_GalTrace_appSec_secTrace
-- name    : GlobalTheory.GalTrace.appSec_secTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:57.12841+00:00
-- url     : https://prove2.me/theorems/71b7a27e-cf6a-5112-a4a1-22b71c8f4d17
-- title:
--   Gal Trace: app Sec sec Trace
-- statement:
--   The Gal Trace construction uses the app Sec sec Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L222-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L222-L269

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace

theorem GlobalTheory.GalTrace.appSec_secTrace {Z Y W : Scheme.{0}} {s : Z ⟶ Sp ℂ} [Smooth s] {s' : Y ⟶ Sp ℂ}
    {c : Y ⟶ Z} (hc : c ≫ s = s') [IsFinite c] [Etale c] {sW : W ⟶ Sp ℂ} {π : W ⟶ Z}
    (hπ : π ≫ s = sW) {w : W ⟶ Y} (hw : w ≫ c = π) [Surjective w] {G : Type} [Group G]
    {act : G → (W ⟶ W)} (hG : IsGal π hπ G act)
    (hst : ∀ a b : CxPts sW (RingHom.id ℂ),
      a.1 ≫ w = b.1 ≫ w ↔ ∃ g : G, act g ≫ w = w ∧ b.1 = a.1 ≫ act g)
    {R : Finset G} (hR : ∀ g : G, ∃! r, r ∈ R ∧ act g ≫ w = act r ≫ w)
    (hσ : ∀ r, (act r ≫ w) ≫ c = π) (U : Z.Opens) (hU : IsAffineOpen U) (b : Sec s' (c ⁻¹ᵁ U)) :
    appSec s sW π U (secTrace s s' hU b) =
      ∑ r ∈ R, Sec.res sW (preimage_le (hσ r) U) (appSec s' sW (act r ≫ w) (c ⁻¹ᵁ U) b) := by sorry
