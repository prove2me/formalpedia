-- Prove2me | Theorems.hex_cd.hex_1e.Thm_GlobalTheory_EisCT_absE_eq_one_of_rat
-- name    : GlobalTheory.EisCT.absE_eq_one_of_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:54:35.233827+00:00
-- url     : https://prove2.me/theorems/cd1e8c5f-2a8d-59c3-998e-e6082cac2bcd
-- title:
--   Eis CT: abs E eq one of rat
-- statement:
--   The Eis CT construction uses the abs E eq one of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineSumUnipotentInvariant.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineSumUnipotentInvariant.lean#L41-L62

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineSumUnipotentInvariant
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
open GlobalTheory GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.EisCT.absE_eq_one_of_rat {x : Matrix (Fin n) (Fin 1) E} (hx : ∃ i, x i 0 ≠ 0) (t : ratPts σ J)
    (l : (AF F ⊗[F] E)ˣ) (hl : (matHom _ σ J t.1).1 * adMat F x = l.1 • adMat F x) : absE F E l = 1 := by sorry
