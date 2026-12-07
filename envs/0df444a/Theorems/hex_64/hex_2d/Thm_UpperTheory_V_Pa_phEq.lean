-- Prove2me | Theorems.hex_64.hex_2d.Thm_UpperTheory_V_Pa_phEq
-- name    : UpperTheory.V.Pa.phEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:09.310067+00:00
-- url     : https://prove2.me/theorems/642d0bf1-4dd2-5399-badd-dd57366731c1
-- title:
--   Pa: ph Eq
-- statement:
--   The Pa construction uses the ph Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/TwistedCocycleApplyOne.lean#L271-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/EpsilonEtaMatrices/TwistedCocycleApplyOne.lean#L271-L288

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_b3.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_FinTwLc
import Definitions.hex_58.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_LcOfOpen
import Definitions.hex_e5.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DdSumZero
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlSub
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_cb.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_TwistedCocycleApplyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.phEq :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (m : ℕ), PhiCond G0.Γ l → (∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) → ∀ᶠ N in atTop, ∀ j, k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) = k.ρ1 (x.Am m) (T.sg j) ∧ epsD k (x.Am m) ((T.h N).p (T.ph N j)) = 1 ∧ ∀ z ∈ TwZ k (x.Am m), z ((T.h N).p₀ (T.ph N j)) = z (T.sg j) := by sorry
