-- Prove2me | Theorems.hex_55.hex_79.Thm_GlobalTheory_ArchComm_mul_transpose_eq_zero_of_at
-- name    : GlobalTheory.ArchComm.mul_transpose_eq_zero_of_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:08.371221+00:00
-- url     : https://prove2.me/theorems/5579b8ef-f283-5818-88ce-de03aed610bd
-- title:
--   Arch Comm: mul transpose eq zero of at
-- statement:
--   The Arch Comm construction uses the mul transpose eq zero of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoTypeStableArchimedean.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoTypeStableArchimedean.lean#L38-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructureStatement
import Definitions.hex_cb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ArchComm
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {m n k : ℕ}

theorem GlobalTheory.ArchComm.mul_transpose_eq_zero_of_at {z : Matrix (Fin k) (Fin n) (AE F E)} (hz : At (evI F) z) {v : Pl F}
    {w : Matrix (Fin m) (Fin n) (AE F E)} (hw : At (evFin F v) w) : w * zᵀ = 0 := by sorry
