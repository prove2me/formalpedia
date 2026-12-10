-- Prove2me | Theorems.hex_73.hex_59.Thm_Formalism_L2_Col_kOneType_block_matrix
-- name    : Formalism.L2.Col.kOneType_block_matrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:18:45.722847+00:00
-- url     : https://prove2.me/theorems/7359c4ae-7502-54c7-ac1d-997e8f01d97e
-- title:
--   Col: k One Type block matrix
-- statement:
--   The Col construction uses the k One Type block matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L543-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L543-L569

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.kOneType_block_matrix (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {N n cc : ℕ} (hN : N = n + 1) (hcc : 1 ≤ cc)
    (g : Sp E N ≃ₗ[E] Sp E N) (hg : IsKOneType P q cc g) (hg' : IsKOneType P q cc g.symm) :
    let A : Matrix (Fin (N - 1 + 0)) (Fin (N - 1 + 0)) (𝓞 E ⧸ P.asIdeal) :=
      Matrix.of fun i j => redP P (g (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    let Ai : Matrix (Fin (N - 1 + 0)) (Fin (N - 1 + 0)) (𝓞 E ⧸ P.asIdeal) :=
      Matrix.of fun i j => redP P (g.symm (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    (Ai * A = 1 ∧ A * Ai = 1) ∧ ((redMQ P g.toLinearMap).det = A.det ∧ (redMQ P g.symm.toLinearMap).det = Ai.det) ∧
      ∀ (r d : ℕ) (hnd : N - 1 + 0 = r + d),
        ((redMQ P g.toLinearMap).submatrix (brI (show N = r + (d + 1) by omega)) (brI (show N = r + (d + 1) by omega))).det =
          (A.submatrix (brI hnd) (brI hnd)).det := by sorry
