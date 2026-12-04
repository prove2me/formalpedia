-- Prove2me | Theorems.hex_b9.hex_2c.Thm_GlobalTheory_PureMatch_Transport_PrimFrameTr_trM_symm
-- name    : GlobalTheory.PureMatch.Transport.PrimFrameTr.trM_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:10:49.019097+00:00
-- url     : https://prove2.me/theorems/b92cfac3-3fc4-546e-817a-0ee87485a6c5
-- title:
--   Prim Frame Tr: tr M symm
-- statement:
--   The Prim Frame Tr construction uses the tr M symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveFrameMatrixTransportIff.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveFrameMatrixTransportIff.lean#L87-L88

import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_74.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveFrameMatrixTransportIff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
noncomputable section
open GlobalTheory GlobalTheory.PureMatch GlobalTheory.PureMatch.Transport
open GlobalTheory.PureMatch.Transport.PrimFrameTr
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {j : k ≃+* k'}

theorem GlobalTheory.PureMatch.Transport.PrimFrameTr.trM_symm {A D A₂ D₂ : Type} (rA : A₂ ≃ A) (cD : D₂ ≃ D) (Z : Matrix A D k) :
    trM j.symm rA.symm cD.symm (trM j rA cD Z) = Z := by sorry
