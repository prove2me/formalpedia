-- Prove2me | Theorems.hex_89.hex_00.Thm_GlobalTheory_Reg_GenericFlagInj_genPt_inj
-- name    : GlobalTheory.Reg.GenericFlagInj.genPt_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:12:57.66855+00:00
-- url     : https://prove2.me/theorems/8900f228-132e-58be-bfe7-152bff237ead
-- title:
--   Generic Flag Inj: gen Pt inj
-- statement:
--   The Generic Flag Inj construction uses the gen Pt inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CompEmbEqOfFrBor.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CompEmbEqOfFrBor.lean#L31-L34

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EqOfUnitriangularOfEqLowerMul
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompEmbEqOfFrBor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.GenericFlagInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.Reg.GenericFlagInj.genPt_inj {Z Z' : Comp Xo c} (h : genPt Z = genPt Z') : Z = Z' := by sorry
