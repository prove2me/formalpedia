-- Prove2me | Theorems.hex_c6.hex_cd.Thm_GlobalTheory_PtIntCoord_natW_shW
-- name    : GlobalTheory.PtIntCoord.natW_shW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:59:47.294504+00:00
-- url     : https://prove2.me/theorems/c6cd0542-cf63-5160-8fc1-604b3d15d50d
-- title:
--   Pt Int Coord: nat W sh W
-- statement:
--   The Pt Int Coord construction uses the nat W sh W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HyperplaneFormIntegralLocalCoordsMemIntegralSpan.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HyperplaneFormIntegralLocalCoordsMemIntegralSpan.lean#L12-L18

import Mathlib
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_92.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWDelAtrIffStatement
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_ab.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HyperplaneFormIntegralLocalCoordsMemIntegralSpan
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Forms_natW_shW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PtIntCoord

theorem GlobalTheory.PtIntCoord.natW_shW {n : ℕ} (l : DomWeight n) (c : ℤ) : (GlobalTheory.Mem.Col2.shW l c).natW = l.natW := by sorry
