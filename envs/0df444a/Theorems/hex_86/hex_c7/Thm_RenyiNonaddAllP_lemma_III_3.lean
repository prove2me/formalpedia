-- Prove2me | Theorems.hex_86.hex_c7.Thm_RenyiNonaddAllP_lemma_III_3
-- name    : RenyiNonaddAllP.lemma_III_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:02.534297+00:00
-- url     : https://prove2.me/theorems/86c7ca3b-1ffd-5f09-8880-bebcda558d25
-- title:
--   Lemma III.3: $d_H^{(1)}(C,K)=\sup_{H\in B}|h_C(H)-h_K(H)|$ for compact convex $C,K$
-- statement:
--   For nonempty compact convex sets $C,K$ of Hermitian $k\times k$ matrices,
--   $$d_H^{(1)}(C,K)=\sup_{H\in B}|h_C(H)-h_K(H)|,\qquad(28)$$
--   with $d_H^{(1)}$ the trace-norm Hausdorff distance (24), $h_C(H)=\max_{\sigma\in C}\operatorname{Tr}(H\sigma)$ and $B$ the operator-norm unit ball of Hermitian matrices (27).
--
--   Differences from the source:
--   - encoding: compact convex sets C, K ⊆ M^sa_k → additionally C.Nonempty, K.Nonempty; reason: sup/inf over an empty set are undefined in the source; nonemptiness only excludes undefined cases
--   - encoding: h_C(H) = max_{σ∈C} Tr(Hσ) → SuperaddPerm.supportFn C H = sSup Re Tr(Hσ); reason: Tr(Hσ) is real for Hermitian H, σ; the maximum over a nonempty compact set is the supremum
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma III.3, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma III.3** (arXiv:2607.15210v2, p. 7). For nonempty compact convex sets `C, K` of Hermitian
`k × k` matrices, `d_H^{(1)}(C, K) = sup_{H ∈ B} |h_C(H) − h_K(H)|` (28). -/
theorem lemma_III_3 (k : ℕ) (C K : Set (Matrix (Fin k) (Fin k) ℂ))
    (hCh : ∀ X ∈ C, X.IsHermitian) (hKh : ∀ X ∈ K, X.IsHermitian)
    (hCc : IsCompact C) (hKc : IsCompact K) (hCv : Convex ℝ C) (hKv : Convex ℝ K)
    (hCn : C.Nonempty) (hKn : K.Nonempty) :
    hausdorff1 C K =
      sSup ((fun H => |SuperaddPerm.supportFn C H - SuperaddPerm.supportFn K H|) '' opBall k) := by sorry

end RenyiNonaddAllP
