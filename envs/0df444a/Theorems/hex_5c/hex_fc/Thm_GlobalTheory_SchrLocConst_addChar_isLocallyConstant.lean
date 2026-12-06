-- Prove2me | Theorems.hex_5c.hex_fc.Thm_GlobalTheory_SchrLocConst_addChar_isLocallyConstant
-- name    : GlobalTheory.SchrLocConst.addChar_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:09.781811+00:00
-- url     : https://prove2.me/theorems/5cfc5e6a-7ea8-5ffc-98cc-006bad30130a
-- title:
--   Schr Loc Const: add Char is Locally Constant
-- statement:
--   The Schr Loc Const construction uses the add Char is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L13-L23

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open GlobalTheory GlobalTheory.SchrLocConst
open Filter Topology

theorem GlobalTheory.SchrLocConst.addChar_isLocallyConstant {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (ψ : AddChar R ℂ) (hψ : ∀ᶠ y in 𝓝 (0 : R), ψ y = 1) :
    IsLocallyConstant (fun y : R => ψ y) := by sorry
