-- Prove2me | Theorems.hex_92.hex_7e.Thm_GlobalTheory_TypeLeaf_tameSum_of_inputs
-- name    : GlobalTheory.TypeLeaf.tameSum_of_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:11:48.58113+00:00
-- url     : https://prove2.me/theorems/927eed1b-1e2f-5d29-a414-7fdd8c0a5b1b
-- title:
--   Type Leaf: tame Sum of inputs
-- statement:
--   The Type Leaf construction uses the tame Sum of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameSumOfInputs.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameSumOfInputs.lean#L14-L26

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_c3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAwayStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDenseStatement
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSumOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem GlobalTheory.TypeLeaf.tameSum_of_inputs : ∀ D : D7, WildOne D →
    (∀ (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k), D.nd.l i ≠ D.host.g k →
      ∀ s ∈ wildSet D.nd (D.nd.plOm.1 (D.naut.plGw k v)), D.nd.chi i 1 s = 1) →
    GalAway D → FrobDense D → PointPar D → TameSum D := by sorry
