-- Prove2me | Theorems.hex_53.hex_6a.Thm_GlobalTheory_CompanionTheory_GSFin_finite_cohomology_one
-- name    : GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:59:46.578148+00:00
-- url     : https://prove2.me/theorems/536a7adf-9dba-54be-9128-a20325bf3e49
-- title:
--   GSFin: finite cohomology one
-- statement:
--   The GSFin construction uses the finite cohomology one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1UnramifiedOutside.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1UnramifiedOutside.lean#L14-L16

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_03.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermiteFinitelyManyUnramifiedExtensionsStatement
import Definitions.hex_85.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FinitelyManyOpenSubgroupsBoundedIndexStatement
import Definitions.hex_6e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteContinuousCrossedHomomorphismsStatement
import Definitions.hex_73.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHomsStatement
import Definitions.hex_2a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
import Theorems.hex_f5.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_DYdc5_main__7c2f5d5b8d5c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GSFin

theorem GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), ContainsAbove S l → ∀ (A : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside F Ω (S : Set (HeightOneSpectrum (𝓞 F))))) [IsDiscreteRep A], Finite A.V → (∀ a : A.V, (l ^ r) • a = 0) → Finite (cohomology A 1) := by sorry
