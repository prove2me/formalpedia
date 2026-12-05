-- Prove2me | Theorems.hex_62.hex_45.Thm_WeilConjectures_Etale_finite_domain_strictHenselian
-- name    : WeilConjectures.Etale.finite_domain_strictHenselian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:34.750568+00:00
-- url     : https://prove2.me/theorems/624527b6-81be-5d58-b8fe-f29489d0dbbd
-- title:
--   A finite domain over a strictly henselian local ring is strictly henselian local
-- statement:
--   Let $A$ be a strictly henselian local ring and $C$ a finite $A$-algebra which is a domain. Then $C$ is a henselian local ring with separably closed residue field.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.4 (tag 04GH), p. 414. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.finite_domain_strictHenselian
    (A C : Type) [ringA : CommRing A] [henselA : HenselianLocalRing A]
    [sepA : IsSepClosed (ResidueField A)] [ringC : CommRing C]
    [domainC : IsDomain C] [algAC : Algebra A C] [finiteC : Module.Finite A C] :
    ∃ (localC : IsLocalRing C), letI localCInst : IsLocalRing C := localC
      ∃ (_henselC : HenselianLocalRing C), IsSepClosed (ResidueField C) := by sorry
