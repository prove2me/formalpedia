-- Prove2me | Theorems.hex_74.hex_bc.Thm_GlobalTheory_LatBC_repr_of_basis
-- name    : GlobalTheory.LatBC.repr_of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:41:47.78456+00:00
-- url     : https://prove2.me/theorems/74bca15d-e6e5-59e3-afcf-b06cf8ef30f8
-- title:
--   Lat BC: repr of basis
-- statement:
--   The Lat BC construction uses the repr of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L106-L120

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC

theorem GlobalTheory.LatBC.repr_of_basis {O K M M' P : Type} [CommRing O] [Field K] [AddCommGroup M] [Module O M]
    [AddCommGroup M'] [Module K M'] (φ : O →+* K) (f : M →ₛₗ[φ] M') (BO : Module.Basis P O M)
    (BK : Module.Basis P K M') (h : ∀ p, f (BO p) = BK p) (x : M) :
    BK.repr (f x) = Finsupp.mapRange φ φ.map_zero (BO.repr x) := by sorry
