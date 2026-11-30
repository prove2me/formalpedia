-- Prove2me | Theorems.hex_6a.hex_53.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_relIdx_smul_mem
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.relIdx_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:28:36.611259+00:00
-- url     : https://prove2.me/theorems/6a535ed5-6e1f-587e-80f1-6c7fa7c8c0a5
-- title:
--   Mu: rel Idx smul mem
-- statement:
--   The Mu construction uses the rel Idx smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L311-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L311-L314

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_23.hex_21.Thm_Formalism_L2_Th1_H_relIdx_smul_mem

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

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.relIdx_smul_mem {M Λ : AddSubgroup V} {x : V} (hx : x ∈ Λ) : relIdx M Λ • x ∈ M := by sorry
