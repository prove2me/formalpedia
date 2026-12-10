-- Prove2me | Theorems.hex_62.hex_9a.Thm_P2M_GlobalTheory_Mem_Col2_TwLat_natW_shW__4443b698ca20
-- name    : P2M_GlobalTheory_Mem_Col2_TwLat_natW_shW__4443b698ca20
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:12:30.41517+00:00
-- url     : https://prove2.me/theorems/629aade9-0951-56a0-93fc-b9e7f88990d7
-- title:
--   P2 M Global Theory Mem Col2 Tw Lat nat W sh W  4443b698ca20: P2 M Global Theory Mem Col2 Tw Lat nat W sh W  4443b698ca20
-- statement:
--   The P2 M Global Theory Mem Col2 Tw Lat nat W sh W  4443b698ca20 construction uses the P2 M Global Theory Mem Col2 Tw Lat nat W sh W  4443b698ca20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L17-L22

import Mathlib
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_3f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIff
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_f1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleIntegralFormsRowPlaceByPlace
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwLat
open GlobalTheory.Mem.Col2.RowTie

theorem P2M_GlobalTheory_Mem_Col2_TwLat_natW_shW__4443b698ca20 {N : ℕ} (l : DomWeight N) (c : ℤ) : (GlobalTheory.Mem.Col2.shW l c).natW = l.natW := by sorry

alias «GlobalTheory».«Mem».«Col2».«TwLat».«natW_shW'» := P2M_GlobalTheory_Mem_Col2_TwLat_natW_shW__4443b698ca20
