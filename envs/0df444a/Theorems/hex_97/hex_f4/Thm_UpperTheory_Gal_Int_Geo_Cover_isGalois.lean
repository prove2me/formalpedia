-- Prove2me | Theorems.hex_97.hex_f4.Thm_UpperTheory_Gal_Int_Geo_Cover_isGalois
-- name    : UpperTheory.Gal.Int.Geo.Cover.isGalois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:50:14.720676+00:00
-- url     : https://prove2.me/theorems/97f43d8d-c8df-52a0-967b-b7efd4ad5f1a
-- title:
--   Cover: is Galois
-- statement:
--   The Cover construction uses the is Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/IsGrRefl.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/IsGrRefl.lean#L105-L106

import Mathlib
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_51.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IsGrRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois)
open GlobalTheory.HodgeCoh (hodgeH hodgeTrace hodgePull)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo
variable {k : Type} [Field k] {L : Type} [Field L]
attribute [instance] Cover.grp Cover.fin
variable {H : HTower k} {θ : H.Γ → L} {O : Type} [CommRing O] [Algebra O k]

theorem UpperTheory.Gal.Int.Geo.Cover.isGalois (C : Cover H θ O) (h : C.Onto) : IsGalois (pullback.lift C.π H.q C.ov) C.Δ C.a := by sorry
