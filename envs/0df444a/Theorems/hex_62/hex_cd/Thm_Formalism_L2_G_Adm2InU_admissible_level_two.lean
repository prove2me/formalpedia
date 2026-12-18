-- Prove2me | Theorems.hex_62.hex_cd.Thm_Formalism_L2_G_Adm2InU_admissible_level_two
-- name    : Formalism.L2.G.Adm2InU.admissible_level_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:54.492928+00:00
-- url     : https://prove2.me/theorems/62cdb403-8bb5-5f37-bd38-0b81d30f051b
-- title:
--   Adm2 In U: admissible level two
-- statement:
--   The Adm2 In U construction uses the admissible level two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L214-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L214-L245

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.G.Adm2InU.admissible_level_two {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
    {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {C : ℝ}
    (h0 : MemberChainIntegral D) (hT : TwistedPointIntegral D T) (hp0 : PeriodClassSumWeyl D) (hpT : TwistedPeriodAdmissible D Dx T)
    (hS : Serv D L X Y K c Dx T lev Xe ce C) (hE : ErrDefs D L Xe lev K ce) (hET : LevelPrimeSizes D L)
    (ht : Ties9 D L X Y c) (hSd : c.NuServedDef X Y K) (hNT : NuAtTDef D L) (hN : NuInM D L)
    (hGI : ServedHasModel X K) (hF : ∀ w, ParametersFill X K w)
    (hcs : ∀ p : ℕ, p.Prime → IsCs D p → p ∈ L.drop) (hG : LevelPrimeCoprimeStabiliser D)
    (h5 : ∀ u, product_first_zeroth_parts.Conclusion5Sharp D u) (h5T : ∀ u, TwistedColumnBoundAtT Dx T u) {C1 : ℝ}
    (hCL : UsedTuplesBoundByConstant D L Xe C1) (hSg : SgAtG D L Xe C1) (hlin : PerColSmul D) :
    L2BoundAlt D L ∧ FourthComplement D L := by sorry
