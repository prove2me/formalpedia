-- Prove2me | Theorems.hex_d0.hex_f2.Thm_HKOT23_BHH_unitaryMomentMap_vectorization
-- name    : HKOT23.BHH.unitaryMomentMap_vectorization
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:33:04.536075+00:00
-- url     : https://prove2.me/theorems/d0f278b8-606e-59ce-9234-a46a11208dfc
-- title:
--   Vectorization intertwines the unitary moment map with conjugation
-- statement:
--   Let $d,k\in\mathbb N$, let $U\in\mathrm U(d)$, and let $M$ be a matrix on $(\mathbb C^d)^{\otimes(k+1)}$. If $\operatorname{vec}_{d,k}$ denotes the project's moment vectorization and $\mathcal U_{d,k}(U)$ its paired unitary moment operator, then
--   $$\mathcal U_{d,k}(U)\operatorname{vec}_{d,k}(M)=\operatorname{vec}_{d,k}\bigl(U^{\otimes(k+1)}M(U^{\otimes(k+1)})^*\bigr).$$
--
--   This translates fixed moment vectors into tensor-power commutant matrices.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHMomentVectorization.lean`, lines 63–81 (module `Solutions.HKOT23BHHMomentVectorization`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.unitaryMomentMap_vectorization {d k : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ) :
    HKOT23.unitaryMomentMap d k U (HKOT23.BHH.momentVectorization d k M)=
      HKOT23.BHH.momentVectorization d k
        (tensorPower U.val (k+1)*M*(tensorPower U.val (k+1)).conjTranspose) := by sorry
