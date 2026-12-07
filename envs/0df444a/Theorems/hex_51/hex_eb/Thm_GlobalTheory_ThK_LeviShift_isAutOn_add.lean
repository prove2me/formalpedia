-- Prove2me | Theorems.hex_51.hex_eb.Thm_GlobalTheory_ThK_LeviShift_isAutOn_add
-- name    : GlobalTheory.ThK.LeviShift.isAutOn_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:31.719434+00:00
-- url     : https://prove2.me/theorems/51eb0266-beda-5562-928b-4fa384e9087e
-- title:
--   Levi Shift: is Aut On add
-- statement:
--   The Levi Shift construction uses the is Aut On add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTranslateAutomorphicConstantTerm.lean#L60-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTranslateAutomorphicConstantTerm.lean#L60-L84

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_a1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTranslateAutomorphicConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LeviShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {H K : Subgroup (GAd σ J)}

theorem GlobalTheory.ThK.LeviShift.isAutOn_add {φ ψ : GAd σ J → ℂ} (h : IsAutOn σ J H K φ) (h' : IsAutOn σ J H K ψ) : IsAutOn σ J H K (φ + ψ) := by sorry
