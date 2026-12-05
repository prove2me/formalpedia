-- Prove2me | Theorems.hex_53.hex_df.Thm_Algebra_ringKrullDim_atPrime_eq_add_fiber_of_flat
-- name    : Algebra.ringKrullDim_atPrime_eq_add_fiber_of_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:07.817848+00:00
-- url     : https://prove2.me/theorems/53dfd244-6b61-577a-a12a-1b199cf4cab4
-- title:
--   Dimension formula for flat maps of noetherian rings
-- statement:
--   Let $R\to S$ be a flat map of noetherian rings and $\mathfrak q$ a prime of $S$ over $\mathfrak p$. Then $\dim S_{\mathfrak q}=\dim R_{\mathfrak p}+\dim S_{\mathfrak q}/\mathfrak pS_{\mathfrak q}$, and $\dim R_{\mathfrak p}\le\dim S_{\mathfrak q}$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 112.7 (tag 00ON), p. 269. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Algebra
set_option autoImplicit false
universe u v

theorem Algebra.ringKrullDim_atPrime_eq_add_fiber_of_flat
    (R : Type u) (S : Type v) [hRingR : CommRing R] [hRingS : CommRing S]
    [hAlgebraRS : Algebra R S] [hNoetherianR : IsNoetherianRing R] [hNoetherianS : IsNoetherianRing S] [hFlatRS : Module.Flat R S]
    (p : Ideal R) [hPrimeP : p.IsPrime] (q : Ideal S) [hPrimeQ : q.IsPrime]
    (hqp : q.comap (algebraMap R S) = p) :
    ringKrullDim (Localization.AtPrime q) =
      ringKrullDim (Localization.AtPrime p) +
        ringKrullDim (Localization.AtPrime q ⧸
          p.map ((algebraMap S (Localization.AtPrime q)).comp (algebraMap R S))) ∧
    ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime q) := by sorry
