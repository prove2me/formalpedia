-- Prove2me | Theorems.hex_73.hex_af.Thm_GlobalTheory_SplitGen_good_nonneg
-- name    : GlobalTheory.SplitGen.good_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:57.645472+00:00
-- url     : https://prove2.me/theorems/73afc0e0-698b-5566-90a4-e815ccab6449
-- title:
--   Split Gen: good nonneg
-- statement:
--   The Split Gen construction uses the good nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAdjoinSplitHeckeGeneratorsDualsSpherical.lean#L61-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAdjoinSplitHeckeGeneratorsDualsSpherical.lean#L61-L116

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_48.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeSplitTopDegreeRecursionStatement
import Definitions.hex_fa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeScalarLabelCompEqShiftDownSplitStatement
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdjoinSplitHeckeGeneratorsDualsSpherical
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitGen
variable {D : D7} (V : HSp D) (P : Pl D.host.E) {M : Type} [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M)
variable {V P π}

theorem GlobalTheory.SplitGen.good_nonneg (hP : conjPl P ≠ P) : ∀ s q : ℕ, ∀ d : List ℤ, (∀ x ∈ d, 0 ≤ x) → d.sum = (s : ℤ) →
    (d.map fun x => x ^ 2).sum = (q : ℤ) → Good V P π (Finsupp.single d 1) := by sorry
