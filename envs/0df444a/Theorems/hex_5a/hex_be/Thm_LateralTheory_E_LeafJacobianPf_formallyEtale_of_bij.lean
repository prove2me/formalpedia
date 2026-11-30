-- Prove2me | Theorems.hex_5a.hex_be.Thm_LateralTheory_E_LeafJacobianPf_formallyEtale_of_bij
-- name    : LateralTheory.E.LeafJacobianPf.formallyEtale_of_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:55.898475+00:00
-- url     : https://prove2.me/theorems/5abe793f-4237-586b-a8df-f66c01f88434
-- title:
--   Leaf Jacobian Pf: formally Etale of bij
-- statement:
--   The Leaf Jacobian Pf construction uses the formally Etale of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L22-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L22-L53

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_c9.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafJacobianPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafJacobianPf

theorem LateralTheory.E.LeafJacobianPf.formallyEtale_of_bij (A R S : Type) [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    [Algebra R S] [IsScalarTower A R S] [Algebra.FormallySmooth A S]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange A R S)) : Algebra.FormallyEtale R S := by sorry
