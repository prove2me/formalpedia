-- Prove2me | Theorems.hex_9d.hex_68.Thm_IOM_gcmPoly_irreducible
-- name    : IOM.gcmPoly_irreducible
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:19:29.660299+00:00
-- url     : https://prove2.me/theorems/9d683285-4bf1-57f6-9c14-4ff087007810
-- title:
--   §2 — GCM's polynomial is irreducible
-- statement:
--   The polynomial $p(\mathtt{x}) = 1 + \mathtt{x} + \mathtt{x}^2 + \mathtt{x}^7 + \mathtt{x}^{128}$ is irreducible over $\mathrm{GF}(2)$. So reducing products modulo $p$ makes the 128-bit blocks a field with $2^{128}$ elements, which is how the definitions bundle defines the multiplication $a \cdot b$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 3, §2, the irreducible polynomial of GCM

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem gcmPoly_irreducible : Irreducible gcmPoly := by sorry

end IOM
