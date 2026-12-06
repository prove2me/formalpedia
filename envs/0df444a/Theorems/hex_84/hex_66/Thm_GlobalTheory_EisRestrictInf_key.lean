-- Prove2me | Theorems.hex_84.hex_66.Thm_GlobalTheory_EisRestrictInf_key
-- name    : GlobalTheory.EisRestrictInf.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:31.74863+00:00
-- url     : https://prove2.me/theorems/84660e7b-df0e-59e4-9361-4a567690c960
-- title:
--   Eis Restrict Inf: key
-- statement:
--   The Eis Restrict Inf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L30-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L30-L106

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictInf
open Formalism.UG (cT)
variable {R : Type} [CommRing R] (s : R →+* R)

theorem GlobalTheory.EisRestrictInf.key (hs : ∀ a, s (s a) = a) {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A B Jw D : Matrix n n R} {x y : Matrix n (Fin 1) R} {P : Matrix n m R} {Lm : Matrix m n R}
    {d0 : Matrix (Fin 1) (Fin 1) R}
    (hAB : A * B = 1) (hBA : B * A = 1) (hDD : D * D = 1)
    (hmaj : cT s A * Jw * A = D) (hJ : cT s Jw = Jw)
    (hLP : Lm * P = 1)
    (hPi : P * Lm * (1 - x * (cT s y * Jw) - y * (cT s x * Jw)) = 1 - x * (cT s y * Jw) - y * (cT s x * Jw))
    (hxP : cT s x * Jw * P = 0) (hyP : cT s y * Jw * P = 0) (hyx : cT s y * Jw * x = 1)
    (hcar : cT s B * B * x = Jw * y * d0) :
    (Lm * (A * D * B) * P) * (Lm * (A * D * B) * P) = 1 ∧
    cT s (B * P) * (B * P) = (cT s P * Jw * P) * (Lm * (A * D * B) * P) ∧
    (Lm * A) * (B * P) = 1 := by sorry
