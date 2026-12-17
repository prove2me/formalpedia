-- Prove2me | Theorems.hex_98.hex_86.Thm_GlobalTheory_Mum_exists_uCover
-- name    : GlobalTheory.Mum.exists_uCover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:32:14.851037+00:00
-- url     : https://prove2.me/theorems/98862f99-bec5-55eb-8ff2-cd2111b50bb6
-- title:
--   Mum: exists u Cover
-- statement:
--   The Mum construction uses the exists u Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedCoverFiniteExtOfSymmetric.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedCoverFiniteExtOfSymmetric.lean#L20-L39

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinNormalProjectiveModelExistsProof
import Definitions.hex_0b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeIsUnitOfCompleteNormalCharZeroBaseStatement
import Definitions.hex_70.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsThetaSystemBigOddPrimeStatement
import Definitions.hex_bb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBaseStatement
import Definitions.hex_ec.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemSpreadOfLevelFractionFieldStatement
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTupleThetaConstantRatiosGenerateFieldStatement
import Definitions.hex_5b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverPullbackSemiAbelianModelStatement
import Definitions.hex_4d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverFiniteExtOfSymmetric
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_0b.hex_a5.Thm_GlobalTheory_Mum_TraitWit_exists_uCover
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_uCover : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (A : PolAV (Sp (FractionRing R))), (letI := A.isAb.comm; GlobalTheory.ZH.HypS A.A A.L) → ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsLocalRing R₁) (ρ : R →+* R₁) (C : UCover R₁) (a : C.A.A.left ⟶ A.A.left), FinExt ρ ∧ IsFib ρ A C.A a := by sorry
