-- Prove2me | Theorems.hex_54.hex_e7.Thm_GlobalTheory_T_kernelSite_away_of_positive_pair
-- name    : GlobalTheory.T.kernelSite_away_of_positive_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:18:39.602577+00:00
-- url     : https://prove2.me/theorems/54e7404a-dc57-51fa-b94f-f1eca9725743
-- title:
--   T: kernel Site away of positive pair
-- statement:
--   The T construction uses the kernel Site away of positive pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteAwayOfPositivePairStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteAwayOfPositivePairStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePair
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_cf.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePairStatement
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

theorem GlobalTheory.T.kernelSite_away_of_positive_pair : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => KIn t → S.Pos → S.Pair → S.Away) := by sorry
