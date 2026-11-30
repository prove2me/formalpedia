-- Prove2me | Theorems.hex_b9.hex_e3.Thm_O3_Stage9Certificate_ogmgCertificateRhs_eq
-- name    : O3.Stage9Certificate.ogmgCertificateRhs_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:59.574136+00:00
-- url     : https://prove2.me/theorems/b9e391d3-95e2-5ab5-93be-ee144f963a14
-- title:
--   Stage9 Certificate: ogmg Certificate Rhs eq
-- statement:
--   Fully expanded arbitrary-horizon certificate: the value coefficients
--   collapse exactly, leaving only the two signed pairing sums.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L113-L126
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L113-L126

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.ogmgCertificateRhs_eq (n : ℕ) (kappa psi : ℕ → ℝ)
    (pairTerm : ℕ → ℕ → ℝ) (hkappa0 : kappa 0 = 1) :
    ogmgCertificateRhs n kappa psi pairTerm =
      psi 0 - ogmgPairingAggregate n kappa pairTerm := by sorry
