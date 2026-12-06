-- Prove2me | Theorems.hex_d9.hex_c3.Thm_GlobalTheory_EisCTMid_midSum_left_invariant
-- name    : GlobalTheory.EisCTMid.midSum_left_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:37.014551+00:00
-- url     : https://prove2.me/theorems/d9c38fb4-0a48-5910-8ae3-fb72d24d4d6f
-- title:
--   Eis CTMid: mid Sum left invariant
-- statement:
--   The Eis CTMid construction uses the mid Sum left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermRationalUnipotent.lean#L163-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinConstantTermRationalUnipotent.lean#L163-L176

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermRationalUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory.EisCTMid

theorem GlobalTheory.EisCTMid.midSum_left_invariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ ν ∈ ratPts σ J, ν ∈ unipRad σ J (col0 X) → ∀ (s : ℂ) (g : GAd σ J),
    GlobalTheory.EisCT.midSum σ J (col0 X) T h s (ν * g) = GlobalTheory.EisCT.midSum σ J (col0 X) T h s g := by sorry
