-- Prove2me | Theorems.hex_7a.hex_d1.Thm_GlobalTheory_Mum_has_of_galois_action
-- name    : GlobalTheory.Mum.has_of_galois_action
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:01:49.994508+00:00
-- url     : https://prove2.me/theorems/7ad19db1-a192-505d-84a5-7918deeebc5e
-- title:
--   Mum: has of galois action
-- statement:
--   The Mum construction uses the has of galois action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedSemiAbelianGaloisDescent.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedSemiAbelianGaloisDescent.lean#L18-L28

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibre
import Definitions.hex_16.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOfGalAct
import Definitions.hex_cf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNearGaloisQuotient
import Definitions.hex_39.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapClosedPointOfFinite
import Definitions.hex_ad.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedSemiAbelianGaloisDescent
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

theorem GlobalTheory.Mum.has_of_galois_action : ∀ (R R' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), Base R → FinExt ρ → IsGal ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G'), GalAct ρ hD U' → Has D := by sorry
