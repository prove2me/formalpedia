-- Prove2me | Theorems.hex_92.hex_4e.Thm_GlobalTheory_ThK_LeviShift_conj_mem_unip
-- name    : GlobalTheory.ThK.LeviShift.conj_mem_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:19.630486+00:00
-- url     : https://prove2.me/theorems/924ec712-d84a-51d2-8ce2-59cc7d8fd59c
-- title:
--   Levi Shift: conj mem unip
-- statement:
--   The Levi Shift construction uses the conj mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTranslateAutomorphicConstantTerm.lean#L108-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTranslateAutomorphicConstantTerm.lean#L108-L131

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_a1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTranslateAutomorphicConstantTerm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.ThK.LeviShift.conj_mem_unip {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {P : Plane E n n₁} {t : (AE F E)ˣ} {m : UA σ Y.J}
    (hm : IsLevi (W₁ := Y₁) P t 1 m) {u : UA σ Y.J} (hu : u ∈ unip σ Y P) : m * u * m⁻¹ ∈ unip σ Y P := by sorry
