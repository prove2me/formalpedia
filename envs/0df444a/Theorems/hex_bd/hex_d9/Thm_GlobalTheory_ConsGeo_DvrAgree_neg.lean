-- Prove2me | Theorems.hex_bd.hex_d9.Thm_GlobalTheory_ConsGeo_DvrAgree_neg
-- name    : GlobalTheory.ConsGeo.DvrAgree.neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:54.854496+00:00
-- url     : https://prove2.me/theorems/bdd9612d-3f54-59ff-987b-2358376e5d86
-- title:
--   Dvr Agree: neg
-- statement:
--   The Dvr Agree construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConsAgree.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConsAgree.lean#L24-L28

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ConsGeo

theorem GlobalTheory.ConsGeo.DvrAgree.neg {X₁ X₂ : Scheme.{0}} [IsIntegral X₁] [IsIntegral X₂] {θ : X₂.functionField →+* X₁.functionField}
    {D₁ : CartierDiv X₁} {D₂ : CartierDiv X₂} (h : DvrAgree θ D₁ D₂) : DvrAgree θ (-D₁) (-D₂) := by sorry
