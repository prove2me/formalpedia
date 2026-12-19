-- Prove2me | Theorems.hex_b9.hex_84.Thm_UpperTheory_Gal_Spc_exists_invertible_hecke_function_at_finite_places
-- name    : UpperTheory.Gal.Spc.exists_invertible_hecke_function_at_finite_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:38:44.219806+00:00
-- url     : https://prove2.me/theorems/b984a82e-4d2a-5353-a415-9b4f7156398f
-- title:
--   Spc: exists invertible hecke function at finite places
-- statement:
--   The Spc construction uses the exists invertible hecke function at finite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/ExistsInvertibleHeckeFunctionAtFinitePlaces.lean#L66-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/ExistsInvertibleHeckeFunctionAtFinitePlaces.lean#L66-L106

import Definitions.hex_73.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_SeenShapeHolds
import Definitions.hex_f2.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PConvRing
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_11.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsInvertibleHeckeFunctionAtFinitePlaces
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_2c.hex_0f.Thm_GlobalTheory_Mean4O_TiePs_conv
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG (Hecke conv dosetInd IsCommensurated)
open UpperTheory.Gal.W2.Seed
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Spc
variable {X M M' : Type} [Group X] [Group M] [Group M']

theorem UpperTheory.Gal.Spc.exists_invertible_hecke_function_at_finite_places : ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (ι : Type) (M' : ι → Type) [∀ w, Group (M' w)] (L : ∀ w, Loc X (M' w))
    (I : ∀ w, Subgroup (M' w)) (t : ∀ w, M' w) (W : Finset ι),
    (∀ w ∈ W, (L w).Fact T.K (I w) ∧ T.L.Apart (L w) ∧ ∀ w' ∈ W, w ≠ w' → (L w).Apart (L w')) →
    (∀ w ∈ W, IsCommensurated (I w) ∧ ∃ φ ∈ Hecke ℂ (I w), conv (I w) φ (dosetInd ℂ (I w) (t w)) = dosetInd ℂ (I w) 1) →
    ∃ τ ∈ Subgroup.closure {y | ∃ w ∈ W, y = (L w).loc (t w)}, T.L.pr τ = 1 ∧ (∀ w ∈ W, (L w).pr τ = t w) ∧
      (∀ h, T.L.pr h = 1 → (∀ w ∈ W, (L w).pr h = 1) → conv T.K₀ (T.tf τ) (T.tf h) = conv T.K₀ (T.tf h) (T.tf τ)) ∧
      ∃ u' ∈ Hecke ℂ T.K₀, conv T.K₀ u' (T.tf τ) = T.tf 1 := by sorry
