-- Prove2me | Theorems.hex_5a.hex_18.Thm_GlobalTheory_SchrLocConst_schr_isLocallyConstant
-- name    : GlobalTheory.SchrLocConst.schr_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:59:03.629212+00:00
-- url     : https://prove2.me/theorems/5a18c7c1-bf81-538f-9d7c-27835bd9034e
-- title:
--   Schr Loc Const: schr is Locally Constant
-- statement:
--   The Schr Loc Const construction uses the schr is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L36-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L36-L73

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.SchrLocConst.schr_isLocallyConstant {R : Type} [CommRing R] [Invertible (2 : R)] [TopologicalSpace R]
    [IsTopologicalRing R] {κ : Type} [Fintype κ] (ψ : AddChar R ℂ)
    (hψ : ∀ᶠ y in 𝓝 (0 : R), ψ y = 1) (f : (κ → R) → ℂ) (hf : f ∈ SB (κ → R)) :
    IsLocallyConstant fun u : (κ → R) × (κ → R) => schr ψ u f := by sorry
