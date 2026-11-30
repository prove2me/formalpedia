-- Prove2me | Theorems.hex_c6.hex_bc.Thm_SignFreeOracle_OTMKit_efficientThreshold_dyadic
-- name    : SignFreeOracle.OTMKit.efficientThreshold_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:55:28.909361+00:00
-- url     : https://prove2.me/theorems/c6bc7a27-85e7-50e1-bc80-8a3f361a1aea
-- title:
--   Constant dyadic thresholds are efficient
-- statement:
--   **Constant dyadic thresholds are efficiently computable.**
--
--   For all natural numbers $a$ and $b$, the constant threshold function
--
--   $$
--   (n,k)\ \longmapsto\ \frac{a}{2^{b}}
--   $$
--
--   is an efficient threshold in the sense of the StoqMA definition: there is a polynomial-time oracle Turing machine which on input $(1^n,1^k)$ outputs a dyadic encoding of the value $a/2^b$.
--
--   Completeness and soundness thresholds of StoqMA verifiers are required to be efficiently computable; this lemma certifies the constant thresholds such as $3/4$, $9/16$, $13/16$, $11/16$ used in the separation.
-- source:
--   StoqMA threshold condition, Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Definition of StoqMA (Sec. 2)

import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA

set_option autoImplicit false

namespace SignFreeOracle.OTMKit

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem efficientThreshold_dyadic (a b : ℕ) :
    EfficientThreshold (fun _ => (a : ℝ) / 2 ^ b) := by sorry

end SignFreeOracle.OTMKit
