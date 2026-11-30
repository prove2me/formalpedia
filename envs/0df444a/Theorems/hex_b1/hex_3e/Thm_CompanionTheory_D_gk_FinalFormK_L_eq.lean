-- Prove2me | Theorems.hex_b1.hex_3e.Thm_CompanionTheory_D_gk_FinalFormK_L_eq
-- name    : CompanionTheory.D.gk.FinalFormK.L_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:17:28.464353+00:00
-- url     : https://prove2.me/theorems/b13e53b3-600f-5a67-8bac-7ba80aee51e5
-- title:
--   Final Form K: L eq
-- statement:
--   The Final Form K construction uses the L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L150-L156

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem CompanionTheory.D.gk.FinalFormK.L_eq (X : Obj k r) (Z : Mx k r) : L X Z = LR X (reH k r Z) + Complex.I • LR X (imH k r Z) := by sorry
