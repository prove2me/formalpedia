-- Prove2me | Theorems.hex_cc.hex_66.Thm_GlobalTheory_FunObj_highestWeight_below
-- name    : GlobalTheory.FunObj.highestWeight_below
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:55.94484+00:00
-- url     : https://prove2.me/theorems/cc6627b2-e598-5fcb-85fb-f09cfb7fe995
-- title:
--   Fun Obj: highest Weight below
-- statement:
--   The Fun Obj construction uses the highest Weight below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L20-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L20-L59

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset

theorem GlobalTheory.FunObj.highestWeight_below {a b t : ℕ} (hb : b = a + t) {E F : Finset ℚ} (c : ℚ) (hE : E.card = a)
    (hFe : F = E ∪ TPar.block c t) (hlt : ∀ x ∈ E, ∀ y ∈ TPar.block c t, y < x) (hF : F.card = b) :
    (∀ r : Fin a, highestWeight F hF (Fin.castLE (by omega) r) = highestWeight E hE r - (t : ℚ) / 2) ∧
      ∀ r : Fin b, a ≤ r.1 → highestWeight F hF r = c + (a : ℚ) / 2 := by sorry
