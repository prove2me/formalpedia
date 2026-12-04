-- Prove2me | Theorems.hex_86.hex_34.Thm_DiscreteGroups_sglob_DzType_narrowBig_of_leaves
-- name    : DiscreteGroups.sglob.DzType.narrowBig_of_leaves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:44:10.693751+00:00
-- url     : https://prove2.me/theorems/8634344b-69bc-5ebb-9cfe-95662f1e7da3
-- title:
--   Dz Type: narrow Big of leaves
-- statement:
--   The Dz Type construction uses the narrow Big of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L325-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L325-L330

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.narrowBig_of_leaves (H1 : LCusp) (H2 : LDepth) (H3 : LTame) (hO : LOneOf) (hP : LPin) (hK : LKondo) (hFE : LFE)
    (hFP : LFinPair) (hPs : LPsi) (hG : LGen) (hR : LRed) (hT : LTw) (hTR : LTameRec) (hE : LGal)
    (cg : DiscreteGroups.sglob.LConv.CuspGen) (art : GlobalTheory.Published.GlobalArtinReciprocity) (chev : GlobalTheory.Published.ChevalleyUnits)
    (hL : GlobalTheory.Published.LocalLanglandsGL) (bern : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : NarrowBig := by sorry
