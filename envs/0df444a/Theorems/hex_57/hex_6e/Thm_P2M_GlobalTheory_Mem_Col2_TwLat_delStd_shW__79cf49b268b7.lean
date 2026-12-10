-- Prove2me | Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Mem_Col2_TwLat_delStd_shW__79cf49b268b7
-- name    : P2M_GlobalTheory_Mem_Col2_TwLat_delStd_shW__79cf49b268b7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:06:32.184907+00:00
-- url     : https://prove2.me/theorems/576e461a-6fb5-547b-ae7d-d215196d0359
-- title:
--   P2 M Global Theory Mem Col2 Tw Lat del Std sh W  79cf49b268b7: P2 M Global Theory Mem Col2 Tw Lat del Std sh W  79cf49b268b7
-- statement:
--   The P2 M Global Theory Mem Col2 Tw Lat del Std sh W  79cf49b268b7 construction uses the P2 M Global Theory Mem Col2 Tw Lat del Std sh W  79cf49b268b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L24-L27

import Mathlib
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_3f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIff
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_f1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleIntegralFormsRowPlaceByPlace
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem P2M_GlobalTheory_Mem_Col2_TwLat_delStd_shW__79cf49b268b7 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {N : ℕ} (lam : ι → DomWeight N) (c : ℤ) :
    delStd K (fun τ => GlobalTheory.Mem.Col2.shW (lam τ) c) = delStd K lam := by sorry

alias «GlobalTheory».«Mem».«Col2».«TwLat».«delStd_shW'» := P2M_GlobalTheory_Mem_Col2_TwLat_delStd_shW__79cf49b268b7
