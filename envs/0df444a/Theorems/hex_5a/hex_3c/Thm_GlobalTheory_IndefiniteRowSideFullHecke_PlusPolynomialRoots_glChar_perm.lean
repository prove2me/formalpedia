-- Prove2me | Theorems.hex_5a.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_glChar_perm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.glChar_perm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:15.14748+00:00
-- url     : https://prove2.me/theorems/5a3c8d83-d71f-53c0-a58b-228305d0478d
-- title:
--   Plus Polynomial Roots: gl Char perm
-- statement:
--   The Plus Polynomial Roots construction uses the gl Char perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/EllipticPartTestData.lean#L170-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/EllipticPartTestData.lean#L170-L174

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
variable {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.glChar_perm (μ : Fin r → ℤ) (a : Fin r → ℂ) (s : Equiv.Perm (Fin r)) : glChar μ (a ∘ s) = glChar μ a := by sorry
