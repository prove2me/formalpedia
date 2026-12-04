-- Prove2me | Theorems.hex_66.hex_67.Thm_DiscreteGroups_sglob_DzType_lMatchBig_of
-- name    : DiscreteGroups.sglob.DzType.lMatchBig_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:54:13.829059+00:00
-- url     : https://prove2.me/theorems/66675d4c-6c58-5adc-b35f-ffff669be7fd
-- title:
--   Dz Type: l Match Big of
-- statement:
--   The Dz Type construction uses the l Match Big of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L254-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzMatchCut.lean#L254-L303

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

theorem DiscreteGroups.sglob.DzType.lMatchBig_of (H1 : LCusp) (H2 : LDepth) (HO : LOne) (HP : LPin) (HK : LKondo) (HFP : FinPair) (HPs : LPsi)
    (HG : GenSph) (HR : Red) (HT : LTw) (HE : GalEps) : LMatchBig := by sorry
