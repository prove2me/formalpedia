-- Prove2me | Theorems.hex_96.hex_58.Thm_ColomboGeneralK2_VandermondeKernel_normalizedYpair_hcompl
-- name    : ColomboGeneralK2.VandermondeKernel.normalizedYpair_hcompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:16.295345+00:00
-- url     : https://prove2.me/theorems/96582e09-7261-5d66-a66f-85ccf7a82545
-- title:
--   Vandermonde Kernel: normalized Ypair hcompl
-- statement:
--   The complementary-minor identity for the row-normalized coefficient
--   kernel.  The scalar is exactly the Vandermonde product, with positive sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L112-L123
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L112-L123

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.normalizedYpair_hcompl (m : Nat) (x : Fin (2 * m) → K) :
    ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      ColomboGeneralK2.selectedPairDetFinset (Xpair m x) S =
        vandermondeProduct m x *
          ColomboGeneralK2.selectedPairDetFinset (m := 2)
            (normalizedYpair m x) Sᶜ := by sorry
