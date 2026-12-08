-- Prove2me | Theorems.hex_4c.hex_53.Thm_GlobalTheory_T_frame_matrix_diagonal_mod_level_of_diagonal_action
-- name    : GlobalTheory.T.frame_matrix_diagonal_mod_level_of_diagonal_action
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:42:47.60429+00:00
-- url     : https://prove2.me/theorems/4c538c53-5945-5678-b4eb-182dbaa306c9
-- title:
--   T: frame matrix diagonal mod level of diagonal action
-- statement:
--   The T construction uses the frame matrix diagonal mod level of diagonal action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixDiagonalModLevelOfDiagonalActionStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FrameMatrixDiagonalModLevelOfDiagonalActionStatement.lean#L18-L19

import Mathlib
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixDiagonalModLevelOfDiagonalAction
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjectionMovesTypeVectorsModLevel
import Definitions.hex_77.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsCharacterEqLinkedFrameCharacter
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameMatrixDiagonalModLevelOfDiagonalActionStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis GlobalTheory.LevNorm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frame_matrix_diagonal_mod_level_of_diagonal_action : ∀ (I : AutInst) (g : ℕ) (b : ℕ → VA I) (β : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) (Y : I.Gf) (d : Fin I.n → Formalism.L2.Herm.intAf I.F I.E), IsLiftFrame I g b β → (∀ y ∈ I.Lf, I.fmat Y *ᵥ y ∈ I.Lf) → (∀ y ∈ I.Lf, I.fmat Y⁻¹ *ᵥ y ∈ I.Lf) → (∀ j : Fin I.n, I.fmat Y *ᵥ b j.val - (d j).1 • b j.val ∈ mL I g) → ∃ x : GL (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E), frGL β x = (Y : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∧ ∀ i j, ZMod' I g (((x : Matrix (Fin I.n) (Fin I.n) (Formalism.L2.Herm.intAf I.F I.E)) - Matrix.diagonal d) i j).1 := by sorry
