-- Prove2me | Theorems.hex_8e.hex_e4.Thm_GlobalTheory_HeightCounting_Up_kept_trans
-- name    : GlobalTheory.HeightCounting.Up.kept_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T08:44:56.260241+00:00
-- url     : https://prove2.me/theorems/8ee46215-5bc8-5153-9d77-0975c582ef93
-- title:
--   Up: kept trans
-- statement:
--   The Up construction uses the kept trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PositionStageMovesGeometric.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PositionStageMovesGeometric.lean#L28-L37

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_8c.hex_07.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotGeoClFalse
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_94.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsPassToMovedDivisionLatticesHeightsStatement
import Definitions.hex_31.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeptChoiceUpperLatticeStatement
import Definitions.hex_a8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralStageDataTransferLatticesHeightsStatement
import Definitions.hex_cd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionGeometryScalarsTransferSetDivisionStatement
import Definitions.hex_96.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GridStaircaseLatticeFirstColumnTransportStages
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PositionStageMovesGeometric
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.Up.kept_trans {D D' D'' : D7} {c : NChoice D} {c' : NChoice D'} {c'' : NChoice D''}
    (h : Kept c c') (h' : Kept c' c'') : Kept c c'' := by sorry
