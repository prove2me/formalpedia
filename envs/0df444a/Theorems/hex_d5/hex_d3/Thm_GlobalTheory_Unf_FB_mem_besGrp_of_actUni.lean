-- Prove2me | Theorems.hex_d5.hex_d3.Thm_GlobalTheory_Unf_FB_mem_besGrp_of_actUni
-- name    : GlobalTheory.Unf.FB.mem_besGrp_of_actUni
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:11:42.850987+00:00
-- url     : https://prove2.me/theorems/d5d3ab4a-34bd-5574-9809-1f9e2916eec1
-- title:
--   FB: mem bes Grp of act Uni
-- statement:
--   The FB construction uses the mem bes Grp of act Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselGroupActionFourierBesselBasePoint.lean#L76-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselGroupActionFourierBesselBasePoint.lean#L76-L102

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_e2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SnocColumnsMovedByUpperUnitriangularIffStatement
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryEmbeddingPreimageOfFixesAnisotropicStatement
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointRationalWithRationalLeftInStatement
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB
variable {D : D7} {σ : ℕ}

theorem GlobalTheory.Unf.FB.mem_besGrp_of_actUni (B : BesLev D σ) (g : GA D B.V) (hg : g ∈ actUni B) : g ∈ besGrp B.d B.o := by sorry
