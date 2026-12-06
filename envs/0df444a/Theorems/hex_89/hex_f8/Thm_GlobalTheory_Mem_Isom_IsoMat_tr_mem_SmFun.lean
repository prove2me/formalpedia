-- Prove2me | Theorems.hex_89.hex_f8.Thm_GlobalTheory_Mem_Isom_IsoMat_tr_mem_SmFun
-- name    : GlobalTheory.Mem.Isom.IsoMat.tr_mem_SmFun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:53:54.442877+00:00
-- url     : https://prove2.me/theorems/89f8ac5a-8958-52f5-b7cd-3fa30e0351d7
-- title:
--   Iso Mat: tr mem Sm Fun
-- statement:
--   The Iso Mat construction uses the tr mem Sm Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L310-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L310-L318

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}

theorem GlobalTheory.Mem.Isom.IsoMat.tr_mem_SmFun (hθ : IsInfFam θ) {φ : GA D V → ℂ} (hφ : φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V) :
    I.tr φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V' := by sorry
