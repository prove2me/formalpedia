-- Prove2me | Theorems.hex_a3.hex_b2.Thm_GlobalTheory_EisRestrictInf_core_C
-- name    : GlobalTheory.EisRestrictInf.core_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:55.912483+00:00
-- url     : https://prove2.me/theorems/a3b239f1-4076-57d0-bf66-0f27c9403f66
-- title:
--   Eis Restrict Inf: core C
-- statement:
--   The Eis Restrict Inf construction uses the core C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L132-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedArchimedeanGlExists.lean#L132-L223

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExists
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

theorem GlobalTheory.EisRestrictInf.core_C : ∀ (n m : ℕ) (C : Matrix (Fin n) (Fin m) ℂ) (L : Matrix (Fin m) (Fin n) ℂ) (J0 θ0 : Matrix (Fin m) (Fin m) ℂ),
    L * C = 1 → J0ᴴ = J0 → θ0 * θ0 = 1 → Cᴴ * C = J0 * θ0 →
    ∃ g : GL (Fin m) ℂ, (∃ ε : Fin m → Bool, g.1ᴴ * J0 * g.1 = Matrix.diagonal fun i => if ε i then 1 else -1) ∧
      (g⁻¹).1ᴴ * (g⁻¹).1 = Cᴴ * C := by sorry
