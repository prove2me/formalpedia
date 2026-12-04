-- Prove2me | Theorems.hex_60.hex_9d.Thm_GlobalTheory_Mem_Isom_map_conj
-- name    : GlobalTheory.Mem.Isom.map_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:53:51.503277+00:00
-- url     : https://prove2.me/theorems/609db2a3-2603-5d0d-a14a-0cf0cbba4be1
-- title:
--   Isom: map conj
-- statement:
--   The Isom construction uses the map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean#L35-L37

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_ac.hex_a6.Thm_GlobalTheory_FockCompare_RealAction_map_conj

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

theorem GlobalTheory.Mem.Isom.map_conj {A B : Type} [CommRing A] [CommRing B] {m n : ℕ} (ι : A →+* B) (P : Matrix (Fin m) (Fin n) A)
    (Q : Matrix (Fin n) (Fin m) A) (x : Matrix (Fin n) (Fin n) A) : (P * x * Q).map ι = P.map ι * x.map ι * Q.map ι := by sorry
