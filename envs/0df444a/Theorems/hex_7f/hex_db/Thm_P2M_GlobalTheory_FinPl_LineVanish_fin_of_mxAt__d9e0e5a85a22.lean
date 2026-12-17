-- Prove2me | Theorems.hex_7f.hex_db.Thm_P2M_GlobalTheory_FinPl_LineVanish_fin_of_mxAt__d9e0e5a85a22
-- name    : P2M_GlobalTheory_FinPl_LineVanish_fin_of_mxAt__d9e0e5a85a22
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:22:04.864736+00:00
-- url     : https://prove2.me/theorems/7fdbd31d-0604-5c3d-b12e-ff9c0fc03d40
-- title:
--   P2 M Global Theory Fin Pl Line Vanish fin of mx At  d9e0e5a85a22: P2 M Global Theory Fin Pl Line Vanish fin of mx At  d9e0e5a85a22
-- statement:
--   The P2 M Global Theory Fin Pl Line Vanish fin of mx At  d9e0e5a85a22 construction uses the P2 M Global Theory Fin Pl Line Vanish fin of mx At  d9e0e5a85a22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLineTranslateOffLatticeKillsContraction.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLineTranslateOffLatticeKillsContraction.lean#L29-L31

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_27.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionHeisenbergInvariantStatement
import Definitions.hex_bb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlacesStatement
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionLeClosureIsotropicHalvesStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_4a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineProjectionMemHomLatticeCompletionStatement
import Definitions.hex_f1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaMapsBesselLineLatticeIffSplitStatement
import Definitions.hex_26.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaSurjectiveSupportedConjugateHalfStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLineTranslateOffLatticeKillsContraction
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LineVanish
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_LineVanish_fin_of_mxAt__d9e0e5a85a22 {P : Pl D → Prop} {m n : ℕ} {u : Mx D m n} (hu : MxAt P u) : u.map (infPart D) = 0 := by sorry

alias «GlobalTheory».«FinPl».«LineVanish».«fin_of_mxAt'» := P2M_GlobalTheory_FinPl_LineVanish_fin_of_mxAt__d9e0e5a85a22
