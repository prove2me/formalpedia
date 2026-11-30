-- Prove2me | Theorems.hex_70.hex_d9.Thm_GlobalTheory_CM_TopDifferential_eq_dualMapR
-- name    : GlobalTheory.CM.TopDifferential.eq_dualMapR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:16:14.22992+00:00
-- url     : https://prove2.me/theorems/70d9a623-4b3e-5beb-9d66-ced703637eba
-- title:
--   Top Differential: eq dual Map R
-- statement:
--   The Top Differential construction uses the eq dual Map R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/NormMulDetGram.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/NormMulDetGram.lean#L15-L22

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_18.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_VolumeFundamentalDomainStdRealBasis
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NormMulDetGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TopDifferential

theorem GlobalTheory.CM.TopDifferential.eq_dualMapR {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {F : DualNumber R →+* DualNumber R'}
    (h₁ : ∀ a, F (algebraMap R _ a) = algebraMap R' _ (f a)) (h₂ : F DualNumber.eps = DualNumber.eps) :
    F = Chart.dualMapR f := by sorry
