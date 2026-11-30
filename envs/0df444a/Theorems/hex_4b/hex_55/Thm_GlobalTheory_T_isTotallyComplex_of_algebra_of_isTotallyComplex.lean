-- Prove2me | Theorems.hex_4b.hex_55.Thm_GlobalTheory_T_isTotallyComplex_of_algebra_of_isTotallyComplex
-- name    : GlobalTheory.T.isTotallyComplex_of_algebra_of_isTotallyComplex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:55:13.969492+00:00
-- url     : https://prove2.me/theorems/4b556a9e-7402-417a-b8f9-877b2021b8e9
-- title:
--   T: is Totally Complex of algebra of is Totally Complex
-- statement:
--   The T construction uses the is Totally Complex of algebra of is Totally Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTotallyComplexOfAlgebraOfIsTotallyComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTotallyComplexOfAlgebraOfIsTotallyComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTotallyComplexOfAlgebraOfIsTotallyComplex
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTotallyComplexOfAlgebraOfIsTotallyComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTotallyComplex_of_algebra_of_isTotallyComplex : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [IsTotallyComplex E], IsTotallyComplex K := by sorry
