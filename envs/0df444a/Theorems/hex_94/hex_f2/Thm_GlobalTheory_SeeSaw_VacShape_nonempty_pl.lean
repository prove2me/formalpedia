-- Prove2me | Theorems.hex_94.hex_f2.Thm_GlobalTheory_SeeSaw_VacShape_nonempty_pl
-- name    : GlobalTheory.SeeSaw.VacShape.nonempty_pl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:51:34.476155+00:00
-- url     : https://prove2.me/theorems/94f211c9-100f-50f7-ac28-b6a6e0e3c274
-- title:
--   Vac Shape: nonempty pl
-- statement:
--   The Vac Shape construction uses the nonempty pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawUnfoldedVacuaOfShapeProof.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawUnfoldedVacuaOfShapeProof.lean#L20-L22

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProofStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumOfVacuaIsVacuumBothStatement
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmoothStatement
import Definitions.hex_c7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedVacuaOfShapeProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.VacShape

theorem GlobalTheory.SeeSaw.VacShape.nonempty_pl (D : D7) : Nonempty (Pl D) := by sorry
