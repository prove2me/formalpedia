-- Prove2me | Theorems.hex_5d.hex_e0.Thm_GlobalTheory_HTRealise_LieCond_smul_add_sub_linearMap_smul_add_eq
-- name    : GlobalTheory.HTRealise.LieCond.smul_add_sub_linearMap_smul_add_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:06:12.812781+00:00
-- url     : https://prove2.me/theorems/5de08e27-be9c-5156-8e6b-1f7710f7f146
-- title:
--   Lie Cond: smul add sub linear Map smul add eq
-- statement:
--   The Lie Cond construction uses the smul add sub linear Map smul add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberGraphFiltrationLieOfMapIntoHodge.lean#L178-L181

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationLieOfMapIntoHodge
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTRealise GlobalTheory.HTRealise.LieCond

theorem GlobalTheory.HTRealise.LieCond.smul_add_sub_linearMap_smul_add_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (f : V →ₗ[k] V) (a : k)
    (X Y P Q : V) : (a • Y + Q) - f (a • X + P) = a • (Y - f X) + (Q - f P) := by sorry
