-- Prove2me | Theorems.hex_af.hex_1e.Thm_GlobalTheory_T_exists_witt_frame_first_column
-- name    : GlobalTheory.T.exists_witt_frame_first_column
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:05:13.645695+00:00
-- url     : https://prove2.me/theorems/af1e72e7-766a-57c5-bd44-ac03363025bb
-- title:
--   T: exists witt frame first column
-- statement:
--   The T construction uses the exists witt frame first column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameFirstColumnStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWittFrameFirstColumnStatement.lean#L12-L17

import Mathlib
import Definitions.hex_25.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumn
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumnStatement
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_witt_frame_first_column : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n n₁ : ℕ) (V : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (V₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n₁)
    (r s i₀ i₁ : ℕ) (H : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Plane E n n₁), B.IsGood σ → V.IsHerm σ B r s → H.IsAdapted σ B V V₁ i₀ i₁ →
    ∃ (m : ℕ) (X Y : Matrix (Fin n) (Fin (m + 1)) E), IsWittFrame σ V.Jᵀ X Y ∧
      col0 X = Matrix.of (fun i (_ : Fin 1) => H.x i) := by sorry
