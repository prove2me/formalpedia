-- Prove2me | Theorems.hex_cb.hex_70.Thm_CityOT_egl_receiver
-- name    : CityOT.egl_receiver
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:04.227137+00:00
-- url     : https://prove2.me/theorems/cb709f3c-073e-557c-ac36-0c4ccce9d515
-- title:
--   EGL receiver privacy (perfect)
-- statement:
--   Let $P$ be a trapdoor permutation family on a finite set $X$ with correct inversion. The sender's view in the EGL protocol consists of its key-generation coins $g$ (hence the key and trapdoor) and the receiver's message $(y_0,y_1)$, where $y_\sigma=f_k(x)$ and $y_{1-\sigma}=y'$ for uniform $x,y'\in X$.
--
--   This view has the same distribution for $\sigma=0$ and $\sigma=1$: for every test $A$,
--   $$\Pr_{g,x,y'}[A(\mathrm{view}_{\sigma=0})=1]=\Pr_{g,x,y'}[A(\mathrm{view}_{\sigma=1})=1].$$
-- source:
--   Even–Goldreich–Lempel 1985, https://doi.org/10.1145/3812.3818; Goldreich, Foundations of Cryptography Vol. 2, §7.3.2, Construction 7.3.6 and Proposition 7.3.7

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **EGL receiver privacy (perfect).** If the trapdoor permutation inverts correctly, the
sender's view (key-generation coins and the receiver's message `(y₀, y₁)`) has the same
distribution for choice `false` and choice `true`: every (unbounded) test `A` accepts with
the same probability. -/
theorem egl_receiver {X : Type} [Fintype X] (P : TDP X) (hP : P.Correct)
    (A : P.G × (X × X) → Bool) :
    prob (fun u : P.G × X × X => A (eglSView P false u.1 u.2.1 u.2.2) = true) =
      prob (fun u : P.G × X × X => A (eglSView P true u.1 u.2.1 u.2.2) = true) := by sorry

end CityOT
