-- Prove2me | Theorems.hex_a1.hex_c8.Thm_GlobalTheory_T_thetaLift_weightSizes_eventually_along_family
-- name    : GlobalTheory.T.thetaLift_weightSizes_eventually_along_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:36:23.447033+00:00
-- url     : https://prove2.me/theorems/a1c8ea08-4958-5113-a42c-63a2a61a6ec9
-- title:
--   T: theta Lift weight Sizes eventually along family
-- statement:
--   The T construction uses the theta Lift weight Sizes eventually along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftWeightSizesEventuallyAlongFamilyStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftWeightSizesEventuallyAlongFamilyStatement.lean#L11-L12

import Mathlib
import Definitions.hex_7a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftWeightSizesEventuallyAlongFamily
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_7f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftWeightSizesEventuallyAlongFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaLift_weightSizes_eventually_along_family : ∀ (eps : ℝ) (Fm : FamP eps), ∃ x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ (i : Fm.Ix x) j, Sizes (Fm.D x i) j (Fm.L x i).sc.b := by sorry
