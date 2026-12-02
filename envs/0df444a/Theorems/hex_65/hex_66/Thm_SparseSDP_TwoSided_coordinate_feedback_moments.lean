-- Prove2me | Theorems.hex_65.hex_66.Thm_SparseSDP_TwoSided_coordinate_feedback_moments
-- name    : SparseSDP.TwoSided.coordinate_feedback_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:41:15.125134+00:00
-- url     : https://prove2.me/theorems/656660e6-1a14-55a0-ad5a-92236b083354
-- title:
--   Equations (332)–(334): feedback moments for the concrete coordinate sampler
-- statement:
--   Let $A$ be a real symmetric $d\times d$ matrix with $d>0$ and $\|A\|\le\omega$. Let $R,B>0$, and normalize an arbitrary vector $v$ by $\psi=v/\|v\|_2$, using the convention $\psi=0$ when $v=0$. From any starting tape cursor and counter, let $I$ be the coordinate returned by the concrete program $\operatorname{sampleCoord}(\psi)$, and put $F=\operatorname{clip}_B(R[A\psi]_I/\psi_I)$. Then $F$ and $F^2$ are integrable, and
--
--   $$
--   |F|\le B,\qquad \mathbb E F^2\le R^2\omega^2,\qquad
--   \left|\mathbb E F-\langle A,R\psi\psi^\top\rangle\right|\le\frac{R^2\omega^2}{B}.
--   $$
--
--   The range bound holds on every tape. These are the feedback estimates in Equations (332)–(334), connected to the implemented coordinate sampler; conditioning on the preceding history reduces to this fixed-input statement. The zero-vector convention is included explicitly.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Lemma 3.2, p. 23, and Eqs. (332)–(334), p. 59. The zero-vector case extends the normalized-input statement by the implementation convention.

import Mathlib
import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
import Definitions.hex_fb.hex_42.Def_SparseSDP_TwoSided_zHat
open Matrix MeasureTheory SparseSDP.TwoSided
open scoped Matrix.Norms.L2Operator

theorem SparseSDP.TwoSided.coordinate_feedback_moments {d : ℕ} [NeZero d] (A : Mat d) (v : Vec d)
    (ω R B : ℝ) (hA : A.IsHermitian) (hω : ‖A‖ ≤ ω) (hR : 0<R) (hB : 0<B)
    (cur cnt : ℕ) :
    let ψ := sphereNormalize v
    let F := fun tape : Tape => zHat A ψ R B (((sampleCoord ψ).exec tape cur cnt).1.1)
    (∀ tape, |F tape| ≤ B) ∧ Integrable F tapeLaw ∧
    Integrable (fun tape => F tape^2) tapeLaw ∧
    (∫ tape, F tape^2 ∂tapeLaw) ≤ R^2*ω^2 ∧
    |(∫ tape, F tape ∂tapeLaw)-hs A (R • vecMulVec ψ ψ)| ≤ R^2*ω^2/B := by sorry
