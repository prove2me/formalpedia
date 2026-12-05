-- Prove2me | Theorems.hex_a7.hex_a7.Thm_WeilConjectures_ArtinApprox_Lemma512_Phi_Hgen
-- name    : WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:43.040408+00:00
-- url     : https://prove2.me/theorems/a7a70a54-5ebe-5005-bf3a-1870a3f52935
-- title:
--   Specializing the generic substitution
-- statement:
--   With the notation of the generic Weierstrass division (`Hgen`, `Φ v`, `ystar v`), $\Phi_v(\mathrm{Hgen}(p))=p(x,y^*)$ for every polynomial $p(x,y)$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Lemma512
open IsLocalRing
open WeilConjectures.ArtinApprox.Formal
universe u
variable (K : Type u) [Field K] (n m d : ℕ)
variable {K n m d}

theorem WeilConjectures.ArtinApprox.Lemma512.Phi_Hgen (v : Vars m d → MvPowerSeries (Fin n) K)
    (p : MvPolynomial (Fin (n + 1) ⊕ Fin m) K) :
    Φ v (Hgen K n m d p) = MvPolynomial.aeval (Sum.elim MvPowerSeries.X (ystar v)) p := by sorry
