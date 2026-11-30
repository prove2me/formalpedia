-- Prove2me | Theorems.hex_da.hex_97.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_indep
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:45.510177+00:00
-- url     : https://prove2.me/theorems/da97bf80-8bfc-5316-811c-bac21dc5b649
-- title:
--   Mu: triple Sum indep
-- statement:
--   The Mu construction uses the triple Sum indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L46-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L46-L80

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_indep (hT : TripleData H α Λ₁ Λ₂ Λ₃)
    {S₂ S₂' S₃ S₃' : Finset V} (h2 : IsReps Λ₁ Λ₂ S₂) (h2' : IsReps Λ₁ Λ₂ S₂') (h3 : IsReps Λ₂ Λ₃ S₃)
    (h3' : IsReps Λ₂ Λ₃ S₃') : tripleSum H α Λ₁ S₂ S₃ = tripleSum H α Λ₁ S₂' S₃' := by sorry
