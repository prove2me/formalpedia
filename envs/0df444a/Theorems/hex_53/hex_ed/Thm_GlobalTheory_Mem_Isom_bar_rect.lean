-- Prove2me | Theorems.hex_53.hex_ed.Thm_GlobalTheory_Mem_Isom_bar_rect
-- name    : GlobalTheory.Mem.Isom.bar_rect
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:41:09.338779+00:00
-- url     : https://prove2.me/theorems/53ed34be-cb79-51d5-a840-d733f03f9850
-- title:
--   Isom: bar rect
-- statement:
--   The Isom construction uses the bar rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L70-L81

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

theorem GlobalTheory.Mem.Isom.bar_rect {m n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {H' : Matrix (Fin m) (Fin m) ℂ} {a : Matrix (Fin m) (Fin n) ℂ}
    {b : Matrix (Fin n) (Fin m) ℂ} (hu : IsUnit H.det) (hu' : IsUnit H'.det) (hb : bᴴ * H * b = H') (hba : b * a = 1)
    (hab : a * b = 1) (Z : Matrix (Fin n) (Fin n) ℂ) : -(H'⁻¹ * (a * Z * b)ᴴ * H') = a * (-(H⁻¹ * Zᴴ * H)) * b := by sorry
