-- Prove2me | Theorems.hex_d3.hex_4b.Thm_GlobalTheory_EisCT_unipRad_cover_of_dual
-- name    : GlobalTheory.EisCT.unipRad_cover_of_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:08.342909+00:00
-- url     : https://prove2.me/theorems/d34ba2f9-8c1a-548d-b7ce-fb3d1e105fba
-- title:
--   Eis CT: unip Rad cover of dual
-- statement:
--   The Eis CT construction uses the unip Rad cover of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalRationalTranslate.lean#L141-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalRationalTranslate.lean#L141-L192

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslate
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
open Formalism.UG (cT cT_mul cT_one)
open GlobalTheory GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.EisCT.unipRad_cover_of_dual (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) {C D : Matrix (Fin n) (Fin r) E}
    (xx : cT (σ : E →+* E) C * J * C = 0) (yy : cT (σ : E →+* E) D * J * D = 0)
    (xy : cT (σ : E →+* E) C * J * D = 1) :
    ∃ K : Set (GAd σ J), IsCompact K ∧ ∀ u ∈ unipRad σ J C, ∃ ν ∈ ratPts σ J, ν ∈ unipRad σ J C ∧ ν * u ∈ K := by sorry
