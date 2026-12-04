-- Prove2me | Theorems.hex_80.hex_7e.Thm_GlobalTheory_DualPull_theta_naturality
-- name    : GlobalTheory.DualPull.theta_naturality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:43.17962+00:00
-- url     : https://prove2.me/theorems/807e5922-16e7-5897-a36a-32692c1d448f
-- title:
--   Dual Pull: theta naturality
-- statement:
--   The Dual Pull construction uses the theta naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualPullback.lean#L187-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualPullback.lean#L187-L194

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open GlobalTheory.LB (resG_resG resG_self homOfLinear)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.DualPull
variable {X Y : Scheme.{0}}
variable {P : Y.Modules} {T : Y.Opens}
variable (f : Y ⟶ X)
variable {F G : X.Modules} {V : X.Opens}

theorem GlobalTheory.DualPull.theta_naturality (φ : F ⟶ G) :
    (Scheme.Modules.pullback f).map (dualMap φ) ≫ theta f F =
      theta f G ≫ dualMap ((Scheme.Modules.pullback f).map φ) := by sorry
