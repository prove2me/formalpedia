-- Prove2me | Theorems.hex_91.hex_c5.Thm_GlobalTheory_WtInterlaceC_good_family
-- name    : GlobalTheory.WtInterlaceC.good_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:49.188341+00:00
-- url     : https://prove2.me/theorems/91c54c09-4c83-5419-ba1f-b3e4d5592073
-- title:
--   Wt Interlace C: good family
-- statement:
--   The Wt Interlace C construction uses the good family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnePowNotMemHeightOneAsIdeal.lean#L150-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnePowNotMemHeightOneAsIdeal.lean#L150-L171

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_d1.hex_6b.Thm_Formalism_HermitianLatticeCounting_P_good_family
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC

theorem GlobalTheory.WtInterlaceC.good_family (A B : ℕ → Finset ℚ) (lo : ℕ) : ∀ n : ℕ,
    (∀ i, lo ≤ i → i < lo + n → Good (-1) 0 0 (A i) (B i)) →
    (∀ i j, lo ≤ i → i < j → j < lo + n → ∀ x ∈ A i ∪ B i, ∀ y ∈ A j ∪ B j, y < x) →
    Good (-1) 0 0 ((Ico lo (lo + n)).biUnion A) ((Ico lo (lo + n)).biUnion B) := by sorry
