-- Prove2me | Theorems.hex_86.hex_2f.Thm_GlobalTheory_PtIntCoord_coP_mem_intSpan
-- name    : GlobalTheory.PtIntCoord.coP_mem_intSpan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:00:33.402326+00:00
-- url     : https://prove2.me/theorems/862f9b2a-94ee-5d89-94b0-6a5b73df0e6c
-- title:
--   Pt Int Coord: co P mem int Span
-- statement:
--   The Pt Int Coord construction uses the co P mem int Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HyperplaneFormIntegralLocalCoordsMemIntegralSpan.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HyperplaneFormIntegralLocalCoordsMemIntegralSpan.lean#L20-L44

import Mathlib
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_92.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWDelAtrIffStatement
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_ab.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HyperplaneFormIntegralLocalCoordsMemIntegralSpan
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

theorem GlobalTheory.PtIntCoord.coP_mem_intSpan : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι) (w : B.places.Pl), ∀ z ∈ ((I.tw l l0 Z).fm u a).ptC, (∃ y ∈ ((I.tw l l0 Z).fm u a).SP w, ((I.tw l l0 Z).fm u a).ptEmb y = z) → ∀ c, GlobalTheory.PerQ.Co.coP I u a w z c ∈ Formalism.MainNotions.product_first_zeroth_parts.IntSpan (I.rec7 l Z) w ((I.rec7 l Z).fm u).sg := by sorry
