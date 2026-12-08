-- Prove2me | Theorems.hex_bc.hex_e9.Thm_HHWYDecoupling_lemma_2_2
-- name    : HHWYDecoupling.lemma_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:17.030349+00:00
-- url     : https://prove2.me/theorems/bce97cd4-b066-56ee-8850-0300c820ab52
-- title:
--   Lemma 2.2 — the Haar twirl of the projected flip: $G=\tfrac12(\tfrac{d_+}{D_+}+\tfrac{d_-}{D_-})F^A+\tfrac12(\tfrac{d_+}{D_+}-\tfrac{d_-}{D_-})1^{AA}$
-- statement:
--   Let $A=\mathbb C^D$, $P$ an orthogonal projection on $A$ of rank $d$ (onto $R\subseteq A$), $F^A$ the flip on $A\otimes A$, $F_R=(P\otimes P)F^A(P\otimes P)$, and $U$ distributed according to the normalized Haar measure on the unitary group of $A$. Then
--   $$G=\mathbb E\big[(U^\dagger\otimes U^\dagger)F_R(U\otimes U)\big]=\frac12\Big(\frac{d_+}{D_+}+\frac{d_-}{D_-}\Big)F^A+\frac12\Big(\frac{d_+}{D_+}-\frac{d_-}{D_-}\Big)1^{AA},$$
--   where $d_\pm=\frac{d^2\pm d}2$ and $D_\pm=\frac{D^2\pm D}2$. Every entry of the random matrix is integrable and the expectation is taken entrywise.
--
--   Differences from the source:
--   - encoding: $\frac{d_-}{D_-}$ at $D=1$ ($D_-=d_-=0$) → Lean's $x/0=0$; reason: at $D=1$ the flip $F^A$ equals $1^{AA}$, so the two $d_-/D_-$ terms cancel and the formula is the paper's under any value of $0/0$
--   - generalization: $A$ a Hilbert space of dimension $D\ge1$ → every $D\in\mathbb N$; reason: at $D=0$ both sides are $0\times0$ matrices; $D\ge1$ is the paper's case
--   - encoding: $\mathbb E$ of a random matrix → entrywise Bochner integral against `QAlgorithms.Schur.unitaryHaar D`, with integrability of each entry asserted; reason: the entries are continuous functions on a compact group; asserting integrability rules out Lean's junk value $0$
--   - encoding: $A$ a $D$-dimensional Hilbert space → $A=\mathbb C^{\mathrm{Fin}\,D}$ (the standard basis indexed by `Fin D`); reason: every $D$-dimensional Hilbert space is unitarily isomorphic to it, and the identity is basis independent; same instances
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Lemma 2.2, p. 5

import Mathlib
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_43.hex_22.Def_HHWYDecoupling_OneShot

open Matrix MeasureTheory
open scoped Kronecker

namespace HHWYDecoupling

/-- **Lemma 2.2**, arXiv:quant-ph/0702005v2, p. 5. Let `A = ℂ^D`, `P` an orthogonal projection on
`A` of rank `d` (onto `R ⊆ A`), `F^A` the flip on `A ⊗ A`, `F_R = (P ⊗ P) F^A (P ⊗ P)` and `U`
Haar distributed on the unitary group of `A` (normalized Haar measure). Then
`G = E[(U† ⊗ U†) F_R (U ⊗ U)] = ½ (d₊/D₊ + d₋/D₋) F^A + ½ (d₊/D₊ − d₋/D₋) 1^{AA}`,
`d_± = (d² ± d)/2`, `D_± = (D² ± D)/2`. The expectation is entrywise (each entry is integrable). -/
theorem lemma_2_2 (D d : ℕ) (P : Matrix (Fin D) (Fin D) ℂ) (hP : IsOrthProj P)
    (hd : P.rank = d) :
    let Dp : ℝ := ((D : ℝ) ^ 2 + D) / 2
    let Dm : ℝ := ((D : ℝ) ^ 2 - D) / 2
    let dp : ℝ := ((d : ℝ) ^ 2 + d) / 2
    let dm : ℝ := ((d : ℝ) ^ 2 - d) / 2
    let G : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
      (((1 / 2 : ℝ) * (dp / Dp + dm / Dm) : ℝ) : ℂ) • swapOp (Fin D) +
        (((1 / 2 : ℝ) * (dp / Dp - dm / Dm) : ℝ) : ℂ) • (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    ∀ p q : Fin D × Fin D,
      Integrable (fun U : Matrix.unitaryGroup (Fin D) ℂ =>
          (((U : Matrix (Fin D) (Fin D) ℂ)ᴴ ⊗ₖ (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) * projSwap P *
            ((U : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (U : Matrix (Fin D) (Fin D) ℂ))) p q)
        (QAlgorithms.Schur.unitaryHaar D) ∧
      ∫ U : Matrix.unitaryGroup (Fin D) ℂ,
          (((U : Matrix (Fin D) (Fin D) ℂ)ᴴ ⊗ₖ (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) * projSwap P *
            ((U : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (U : Matrix (Fin D) (Fin D) ℂ))) p q
          ∂(QAlgorithms.Schur.unitaryHaar D) = G p q := by sorry

end HHWYDecoupling
