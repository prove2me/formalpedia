-- Prove2me | Theorems.hex_b4.hex_18.Thm_GlobalTheory_TwV_Xc_site_move
-- name    : GlobalTheory.TwV.Xc.site_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:34:35.370285+00:00
-- url     : https://prove2.me/theorems/b418393a-4c40-5e69-ae4c-ed6e0805b2f2
-- title:
--   Xc: site move
-- statement:
--   The Xc construction uses the site move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteArithmeticGroupMove.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteArithmeticGroupMove.lean#L18-L35

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameMatricesEqOfSameComponentStatement
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLatticeTupleMoveByRationalIsometryStatement
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteMoveLatticeTupleAtSuccStepStatement
import Definitions.hex_55.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeMovedLatticeTupleStatement
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumMovedLatticeTupleStatement
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleMoveScalarPowerOfPStatement
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteArithmeticGroupMove
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
set_option maxHeartbeats 4000000

theorem GlobalTheory.TwV.Xc.site_move : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    S.Pos → S.Pair → S.Move) := by sorry
