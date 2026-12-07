-- Prove2me | Theorems.hex_b3.hex_a1.Thm_GlobalTheory_LocTypeExt_map_prod_shift
-- name    : GlobalTheory.LocTypeExt.map_prod_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:06.976719+00:00
-- url     : https://prove2.me/theorems/b3a181c3-b5d6-5dfc-8b6b-f3f14bf4f24b
-- title:
--   Loc Type Ext: map prod shift
-- statement:
--   The Loc Type Ext construction uses the map prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L10-L19

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL GlobalTheory.LocTypeGood
open GlobalTheory GlobalTheory.LocTypeExt

theorem GlobalTheory.LocTypeExt.map_prod_shift {α V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : V →ₗ[ℂ] W) (a : α → Module.End ℂ V) (b : α → Module.End ℂ W) (h : ∀ i v, T (a i v) = b i (T v))
    (l : List (α × ℂ)) (v : V) :
    T ((l.map fun p => a p.1 - p.2 • (1 : Module.End ℂ V)).prod v) =
      (l.map fun p => b p.1 - p.2 • (1 : Module.End ℂ W)).prod (T v) := by sorry
