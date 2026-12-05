-- Prove2me | Theorems.hex_7c.hex_0d.Thm_GlobalTheory_CompanionTheory_GE_PSupp_cokernel_supportedIn_preimage
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.cokernel_supportedIn_preimage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:46:35.650365+00:00
-- url     : https://prove2.me/theorems/7c0d5fe6-69cf-5f86-be32-2b401a00567d
-- title:
--   PSupp: cokernel supported In preimage
-- statement:
--   The PSupp construction uses the cokernel supported In preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSupportedInPreimage.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSupportedInPreimage.lean#L11-L26

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_c8.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSupportedInPreimage
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp

theorem GlobalTheory.CompanionTheory.GE.PSupp.cokernel_supportedIn_preimage : ∀ {X : Scheme.{0}} (O : X.Opens) {P : X.Modules} {E : (O : Scheme.{0}).Modules}, P.IsQuasicoherent → E.IsQuasicoherent → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ Bb : Subobject P, ∀ B : Subobject E, (B : (O : Scheme.{0}).Modules).IsQuasicoherent → (∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W = (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W)) → ∀ (C : Set X), (∀ U : X.Opens, IsAffineOpen U → Disjoint (U : Set X) C → secs Bb U = Set.univ) → Scheme.Modules.SupportedIn (cokernel B.arrow) (O.ι.base ⁻¹' C) := by sorry
