-- Prove2me | Theorems.hex_84.hex_2d.Thm_GlobalTheory_Asc_FBL_rat_zlQ
-- name    : GlobalTheory.Asc.FBL.rat_zlQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:46:22.635092+00:00
-- url     : https://prove2.me/theorems/842d7305-3ec6-5a7a-b0ad-08badcb9a580
-- title:
--   FBL: rat zl Q
-- statement:
--   The FBL construction uses the rat zl Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselBasePointIsUnfoldingBasePointSpec.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselBasePointIsUnfoldingBasePointSpec.lean#L27-L30

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpec
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalFullRankBesselBasePointStatement
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselGroupActsBasePointUnitriangularStatement
import Definitions.hex_f0.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselBasePointIsUnfoldingBasePointSpec
import Theorems.hex_cf.hex_17.Thm_GlobalTheory_Unf_FB_rat_zlQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.FBL
variable {D : D7} {σ : ℕ}

theorem GlobalTheory.Asc.FBL.rat_zlQ (B : BesL D σ) : (rat (zlQ B) : Mx D B.L.rank (σ + 1)) = zEll B.L (σ + 1) B.ζ := by sorry
