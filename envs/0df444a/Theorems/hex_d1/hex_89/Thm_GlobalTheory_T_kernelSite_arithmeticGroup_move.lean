-- Prove2me | Theorems.hex_d1.hex_89.Thm_GlobalTheory_T_kernelSite_arithmeticGroup_move
-- name    : GlobalTheory.T.kernelSite_arithmeticGroup_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:00:35.253215+00:00
-- url     : https://prove2.me/theorems/d1894da7-fda5-565a-9ffa-fa4687b0d1f4
-- title:
--   T: kernel Site arithmetic Group move
-- statement:
--   The T construction uses the kernel Site arithmetic Group move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteArithmeticGroupMoveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteArithmeticGroupMoveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteArithmeticGroupMove
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_ff.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteArithmeticGroupMoveStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelSite_arithmeticGroup_move : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => S.Pos → S.Pair → S.Move) := by sorry
