-- Prove2me | Theorems.hex_c1.hex_69.Thm_GlobalTheory_ConeBump_disp_add_x
-- name    : GlobalTheory.ConeBump.disp_add_x
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:52.465487+00:00
-- url     : https://prove2.me/theorems/c1697b4e-2575-5c37-a3ff-7573e868f9c3
-- title:
--   Cone Bump: disp add x
-- statement:
--   The Cone Bump construction uses the disp add x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermAdaptedCompactOpenVolume.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermAdaptedCompactOpenVolume.lean#L18-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_c4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompact
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeBump
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConeBump.disp_add_x {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (v : Pl F) (x₀ : Fin n → E)
    (k : UA σ J) (l : (AE F E)ˣ) (i : Fin n) :
    disp v x₀ k l i + compFin F E v (incV F x₀ i) =
      compFin F E v (l : AE F E) * compFin F E v ((mat k⁻¹ *ᵥ incV F x₀) i) := by sorry
