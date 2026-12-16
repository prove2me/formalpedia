-- Prove2me | Theorems.hex_d0.hex_fd.Thm_GlobalTheory_SiegelTor_eq_zero_iff_subsingleton
-- name    : GlobalTheory.SiegelTor.eq_zero_iff_subsingleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:53:28.035527+00:00
-- url     : https://prove2.me/theorems/d0fd4721-c97f-54ba-8ca7-4b7849853409
-- title:
--   Siegel Tor: eq zero iff subsingleton
-- statement:
--   The Siegel Tor construction uses the eq zero iff subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/EqZeroIffSubsingleton.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/EqZeroIffSubsingleton.lean#L35-L41

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelTor
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {m : ℕ}

theorem GlobalTheory.SiegelTor.eq_zero_iff_subsingleton {φ : InvFun ℤ} (D : DegData R (maximalIdeal R)) {r : Fin m → R}
    {γ : Fin m → LinearMap.BilinForm ℤ D.toPre.X} (hγ : IsCone id φ γ) {c : ℤ}
    (hm : IsMonomial D.toPre r fun i => c • γ i) : m = 0 ↔ Subsingleton D.toPre.X := by sorry
