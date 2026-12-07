-- Prove2me | Theorems.hex_d8.hex_73.Thm_GlobalTheory_CompanionTheory_GE_PSupp_propSupp_of_closed_image
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.propSupp_of_closed_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:51.052616+00:00
-- url     : https://prove2.me/theorems/d8734fe5-6bed-56be-8834-3eb7402f7562
-- title:
--   PSupp: prop Supp of closed image
-- statement:
--   The PSupp construction uses the prop Supp of closed image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemOpenIdealContainment.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedSystemOpenIdealContainment.lean#L18-L34

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupportStatement
import Definitions.hex_6e.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfBadSetClosedFibre
import Definitions.hex_df.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSubsetSupportProper
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuasicoherentOfSecsImage
import Definitions.hex_c8.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSupportedInPreimage
import Definitions.hex_eb.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemOpenIdealContainment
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp

theorem GlobalTheory.CompanionTheory.GE.PSupp.propSupp_of_closed_image : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), IsAdicComplete I A → ∀ {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩; ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, IsCoherent P → IsCoherent E → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ (Sb : Subobject P) (T : (O : Scheme.{0}).IdealSheafData), IsClosed (O.ι '' (T.support : Set (O : Scheme.{0}))) → (∀ V : X.Opens, Disjoint (V : Set X) (O.ι '' (T.support : Set (O : Scheme.{0}))) → secs Sb V = Set.univ) → ∀ Bb : Subobject P, (Bb : X.Modules).IsQuasicoherent → Bb ⊔ powSub I P 1 = Sb → ∀ B : Subobject E, (∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W = (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W)) → PropSupp A B := by sorry
