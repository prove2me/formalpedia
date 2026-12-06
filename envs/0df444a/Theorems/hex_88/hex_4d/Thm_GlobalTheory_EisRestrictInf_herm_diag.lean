-- Prove2me | Theorems.hex_88.hex_4d.Thm_GlobalTheory_EisRestrictInf_herm_diag
-- name    : GlobalTheory.EisRestrictInf.herm_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:19.801472+00:00
-- url     : https://prove2.me/theorems/884deb79-bd33-5b22-ab7c-bebdb1fb7624
-- title:
--   Eis Restrict Inf: herm diag
-- statement:
--   The Eis Restrict Inf construction uses the herm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L115-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L115-L130

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
import Theorems.hex_2c.hex_78.Thm_Formalism_UG_P_herm_diag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.EisRestrictInf.herm_diag {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * A * U = diagonal (fun i => (d i : ℂ)) ∧ (A.PosDef → ∀ i, 0 < d i) := by sorry
