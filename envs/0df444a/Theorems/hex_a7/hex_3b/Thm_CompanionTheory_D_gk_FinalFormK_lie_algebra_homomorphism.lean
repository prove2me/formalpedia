-- Prove2me | Theorems.hex_a7.hex_3b.Thm_CompanionTheory_D_gk_FinalFormK_lie_algebra_homomorphism
-- name    : CompanionTheory.D.gk.FinalFormK.lie_algebra_homomorphism
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:13:29.616056+00:00
-- url     : https://prove2.me/theorems/a73b7680-479b-5fbc-a13f-191e3f553b74
-- title:
--   Final Form K: lie algebra homomorphism
-- statement:
--   The Final Form K construction uses the lie algebra homomorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L158-L161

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

theorem CompanionTheory.D.gk.FinalFormK.lie_algebra_homomorphism : HomLie := by sorry
