-- Prove2me | Theorems.hex_95.hex_4d.Thm_GlobalTheory_Mem_SRe_SxPass_sxMv
-- name    : GlobalTheory.Mem.SRe.SxPass.sxMv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:27:03.198521+00:00
-- url     : https://prove2.me/theorems/954de676-8bed-5c5c-bbec-c12f3d19772f
-- title:
--   Sx Pass: sx Mv
-- statement:
--   The Sx Pass construction uses the sx Mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpectralStageDataTransferLatticesHeights.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpectralStageDataTransferLatticesHeights.lean#L78-L86

import Mathlib
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_ee.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameFOfDiv
import Definitions.hex_e7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsUnique
import Definitions.hex_b9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralComparisonTransportedDivisionLatticeChanStatement
import Definitions.hex_c7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralStageDataTransferLatticesHeights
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.SxPass
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Formalism.MainNotions Formalism.L2.Forms NumberField
  IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 8000000

theorem GlobalTheory.Mem.SRe.SxPass.sxMv : SxMv := by sorry
