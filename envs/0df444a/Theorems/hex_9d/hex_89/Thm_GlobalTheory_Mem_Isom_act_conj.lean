-- Prove2me | Theorems.hex_9d.hex_89.Thm_GlobalTheory_Mem_Isom_act_conj
-- name    : GlobalTheory.Mem.Isom.act_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:41:05.928259+00:00
-- url     : https://prove2.me/theorems/9d893f6e-ae95-5311-b7df-e98a1c5e0f80
-- title:
--   Isom: act conj
-- statement:
--   The Isom construction uses the act conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L103-L107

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

theorem GlobalTheory.Mem.Isom.act_conj {A : Type} [CommRing A] {m n k : ℕ} {P : Matrix (Fin m) (Fin n) A} {Q : Matrix (Fin n) (Fin m) A} (QP : Q * P = 1)
    (h : Matrix (Fin n) (Fin n) A) (x : Matrix (Fin n) (Fin k) A) (y : Matrix (Fin k) (Fin k) A) :
    P * (h * x * y) = P * h * Q * (P * x) * y := by sorry
