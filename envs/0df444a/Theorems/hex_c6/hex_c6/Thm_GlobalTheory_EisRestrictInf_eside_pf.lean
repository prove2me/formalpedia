-- Prove2me | Theorems.hex_c6.hex_c6.Thm_GlobalTheory_EisRestrictInf_eside_pf
-- name    : GlobalTheory.EisRestrictInf.eside_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:29.166598+00:00
-- url     : https://prove2.me/theorems/c6c6e857-cc4f-5fc1-a133-fcfe92a2270e
-- title:
--   Eis Restrict Inf: eside pf
-- statement:
--   The Eis Restrict Inf construction uses the eside pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L265-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L265-L349

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem GlobalTheory.EisRestrictInf.eside_pf : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    (∃ Lm : Matrix (Fin (dim σ J X Y)) (Fin n) E, Lm * P σ J X Y = 1 ∧
      P σ J X Y * Lm * (1 - X.submatrix id (fun _ : Fin 1 => 0) * (Formalism.UG.cT (σ : E →+* E) (Y.submatrix id (fun _ : Fin 1 => 0)) * J) -
        Y.submatrix id (fun _ : Fin 1 => 0) * (Formalism.UG.cT (σ : E →+* E) (X.submatrix id (fun _ : Fin 1 => 0)) * J)) =
      1 - X.submatrix id (fun _ : Fin 1 => 0) * (Formalism.UG.cT (σ : E →+* E) (Y.submatrix id (fun _ : Fin 1 => 0)) * J) -
        Y.submatrix id (fun _ : Fin 1 => 0) * (Formalism.UG.cT (σ : E →+* E) (X.submatrix id (fun _ : Fin 1 => 0)) * J)) ∧
    Formalism.UG.cT (σ : E →+* E) (X.submatrix id (fun _ : Fin 1 => 0)) * J * P σ J X Y = 0 ∧
    Formalism.UG.cT (σ : E →+* E) (Y.submatrix id (fun _ : Fin 1 => 0)) * J * P σ J X Y = 0 ∧
    P σ J X Y * X0 σ J X Y = X.submatrix id Fin.succ ∧ P σ J X Y * Y0 σ J X Y = Y.submatrix id Fin.succ := by sorry
