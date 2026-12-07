-- Prove2me | Theorems.hex_76.hex_63.Thm_GlobalTheory_UseLoc_finiteDimensional_Ks_one
-- name    : GlobalTheory.UseLoc.finiteDimensional_Ks_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:45.492898+00:00
-- url     : https://prove2.me/theorems/7663c3ea-b7d4-5c69-b876-cd2ecc03af9a
-- title:
--   Use Loc: finite Dimensional Ks one
-- statement:
--   The Use Loc construction uses the finite Dimensional Ks one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalKsOne.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalKsOne.lean#L9-L31

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostCompletionLeMaxUnramifiedPadic
import Definitions.hex_6a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
open GlobalTheory GlobalTheory.UseLoc

theorem GlobalTheory.UseLoc.finiteDimensional_Ks_one {l : ℕ} [Fact l.Prime] (K : FinExt l) (hK : K.1 ≤ MaximalUnramifiedExtension l) :
    FiniteDimensional ℚ_[l] ↥(Ks K 1) := by sorry
