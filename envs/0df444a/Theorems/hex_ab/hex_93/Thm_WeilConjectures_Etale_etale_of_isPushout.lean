-- Prove2me | Theorems.hex_ab.hex_93.Thm_WeilConjectures_Etale_etale_of_isPushout
-- name    : WeilConjectures.Etale.etale_of_isPushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:54.423939+00:00
-- url     : https://prove2.me/theorems/ab93e7d1-cc7f-5a0f-aee2-130d1eedde96
-- title:
--   Étaleness is stable under base change
-- statement:
--   If $R\to R'$ is étale and $S'=S\otimes_RR'$ (pushout), then $S\to S'$ is étale.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.etale_of_isPushout {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
    [Algebra.Etale R R'] : Algebra.Etale S S' := by sorry
