-- Prove2me | Theorems.hex_80.hex_b1.Thm_LateralTheory_E_LeafJacobianPf_mapBaseChange_bij
-- name    : LateralTheory.E.LeafJacobianPf.mapBaseChange_bij
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:55.739767+00:00
-- url     : https://prove2.me/theorems/80b17a18-f4c1-565a-a9dc-ada66df2323d
-- title:
--   Leaf Jacobian Pf: map Base Change bij
-- statement:
--   The Leaf Jacobian Pf construction uses the map Base Change bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L7-L20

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

theorem LateralTheory.E.LeafJacobianPf.mapBaseChange_bij (A ι S : Type) [CommRing A] [CommRing S] [Algebra A S]
    [Algebra (MvPolynomial ι A) S] [IsScalarTower A (MvPolynomial ι A) S]
    (hli : LinearIndependent S fun i => KaehlerDifferential.D A S (algebraMap (MvPolynomial ι A) S (X i)))
    (hsp : Submodule.span S (Set.range fun i => KaehlerDifferential.D A S (algebraMap (MvPolynomial ι A) S (X i))) = ⊤) :
    Function.Bijective (KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S) := by sorry
