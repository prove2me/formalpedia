-- Prove2me | Theorems.hex_9c.hex_f1.Thm_LateralTheory_E_t_E3Cut_etale_base_change_fraction_field_of_etale_polynomial_algebra
-- name    : LateralTheory.E.t_E3Cut.etale_base_change_fraction_field_of_etale_polynomial_algebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:55.033828+00:00
-- url     : https://prove2.me/theorems/9cf1c191-0152-52d5-aaf6-3452b5b3fef5
-- title:
--   t E3 Cut: etale base change fraction field of etale polynomial algebra
-- statement:
--   The t E3 Cut construction uses the etale base change fraction field of etale polynomial algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangePolynomialInductionOfLimit.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangePolynomialInductionOfLimit.lean#L9-L30

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_49.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangePolynomialInductionOfLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.t_E3Cut

theorem LateralTheory.E.t_E3Cut.etale_base_change_fraction_field_of_etale_polynomial_algebra (hC3 : C3) (q : ℕ) [NeZero q] (i : ℤ) (T K : Type) [CommRing T] [IsDomain T] [IsLocalRing T]
    [Field K] [Algebra T K] [IsFractionRing T K] (hA : AIC T) (hq : IsUnit (q : T))
    (C : CommRingCat.{0}) (c : CommRingCat.of (Polynomial T) ⟶ C) (hc : Et c) :
    BC q i (CommRingCat.ofHom (algebraMap T K)) (pC (CommRingCat.of T) ≫ c) := by sorry
