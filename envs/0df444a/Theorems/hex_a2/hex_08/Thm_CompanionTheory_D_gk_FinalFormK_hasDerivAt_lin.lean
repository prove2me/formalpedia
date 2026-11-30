-- Prove2me | Theorems.hex_a2.hex_08.Thm_CompanionTheory_D_gk_FinalFormK_hasDerivAt_lin
-- name    : CompanionTheory.D.gk.FinalFormK.hasDerivAt_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:13:40.039568+00:00
-- url     : https://prove2.me/theorems/a20816bf-e79b-5b6c-a029-4628d6ff8c3b
-- title:
--   Final Form K: has Deriv At lin
-- statement:
--   The Final Form K construction uses the has Deriv At lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L73-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/LieAlgebraHomomorphism.lean#L73-L106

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

theorem CompanionTheory.D.gk.FinalFormK.hasDerivAt_lin {X : Obj k r} (hX : X.1.OK) {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {T : X.2.R.H → H'} (hl : Lin (GG k r) X.2.R.σ T) (hb : Bdd (GG k r) (InLieHpk k r) X.2.R.σ T)
    {Z : Mx k r} (hZ : InLieHpk k r Z) (x : M X) (c : X.1.ι) :
    HasDerivAt (fun t => T (act X (ex Z t) x c)) (T (LR X Z x c)) 0 := by sorry
