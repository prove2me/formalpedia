-- Prove2me | Theorems.hex_66.hex_63.Thm_MindUploadLiterature_Constraints_homogeneous_kernel
-- name    : MindUploadLiterature.Constraints.homogeneous_kernel
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:18:47.277892+00:00
-- url     : https://prove2.me/theorems/66630edf-8ca7-51e0-856c-a609d95ab434
-- title:
--   MLF03-L2 Complete characterization of the kernel of the system
-- statement:
--   Suppose all weights are strictly positive. The simultaneous conditions $Lx+C^{\mathsf T}\lambda=0$ and $Cx=0$ are equivalent to the three conditions $Bx=0$, $Cx=0$, and $C^{\mathsf T}\lambda=0$. This describes the remaining non-uniqueness on the node side and on the constraint-multiplier side separately.
-- source:
--   追加定式化 MLF03。動機：Sairanen (2026), From nodes to pathways, Theoryの式(3)・制約付きMNA、およびValidation and Limitations pp.934–935, https://doi.org/10.1162/NETN.a.589 。一般化した有限Gram行列と制約行列についての演習仕様であり、原著の実証結果の形式化ではありません。

import Definitions.hex_d8.hex_8d.Def_MLF_Constraints
open scoped BigOperators

namespace MindUploadLiterature.Constraints
theorem homogeneous_kernel (e n m : ℕ) (B : Matrix (Fin e) (Fin n) ℝ)
    (w : Fin e → ℝ) (hw : ∀ k, 0 < w k) (C : Matrix (Fin m) (Fin n) ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    System B w C z = 0 ↔
    B.mulVec z.1 = 0 ∧ C.mulVec z.1 = 0 ∧ C.transpose.mulVec z.2 = 0 := by sorry
end MindUploadLiterature.Constraints
