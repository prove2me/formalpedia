-- Prove2me | Theorems.hex_6f.hex_6f.Thm_GlobalTheory_VB_Lagr_alg
-- name    : GlobalTheory.VB.Lagr.alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:07:09.461567+00:00
-- url     : https://prove2.me/theorems/6f6f06f7-6e2c-5d66-987a-301cc303f8ad
-- title:
--   Lagr: alg
-- statement:
--   The Lagr construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianShortExact.lean#L22-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianShortExact.lean#L22-L68

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIff
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianShortExact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_QCoh_appLinear_comp
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Limits
open GlobalTheory.LB (resG_self)
open GlobalTheory.Twist (resM resM_self)
open GlobalTheory.QCoh (appLinear appLinear_apply appLinear_comp)
open GlobalTheory GlobalTheory.VB GlobalTheory.VB.Lagr

theorem GlobalTheory.VB.Lagr.alg {R M P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] {g : ℕ} (bM : Module.Basis (Fin (2 * g)) R M) (bP : Module.Basis (Fin g) R P)
    (j : P →ₗ[R] M) (hj : Function.Injective j) (N : Submodule R M)
    (hN : IsCompl (LinearMap.range j) N) (B : M →ₗ[R] Module.Dual R M)
    (hB : Function.Bijective B) (hiso : ∀ s s', B (j s) (j s') = 0)
    (φ : M →ₗ[R] Module.Dual R P) (hφ : ∀ t s, φ t s = B t (j s)) :
    Function.Surjective φ ∧ ∀ t, φ t = 0 → t ∈ LinearMap.range j := by sorry
