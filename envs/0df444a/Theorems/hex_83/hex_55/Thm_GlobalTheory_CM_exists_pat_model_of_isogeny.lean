-- Prove2me | Theorems.hex_83.hex_55.Thm_GlobalTheory_CM_exists_pat_model_of_isogeny
-- name    : GlobalTheory.CM.exists_pat_model_of_isogeny
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:37.805718+00:00
-- url     : https://prove2.me/theorems/83559711-5fc7-5430-a35e-eb905886c77b
-- title:
--   CM: exists pat model of isogeny
-- statement:
--   The CM construction uses the exists pat model of isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPrincipalTripleModelOfIsogenyDedekind.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPrincipalTripleModelOfIsogenyDedekind.lean#L17-L40

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_79.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAVStatement
import Definitions.hex_26.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAbelianSchemeModelOfIsogenyDedekind
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SmoothOfRelativeDimensionOfFibre
import Definitions.hex_3f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTripleOfAbelianModelDedekindStatement
import Definitions.hex_86.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIsogenousDedekindStatement
import Definitions.hex_6e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPrincipalTripleModelOfIsogenyDedekind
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
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.CM.exists_pat_model_of_isogeny : ThetaUnifAV → Out.Laws → Out.Laws2 → HomExtDvr → Published.KernelFiniteFlatSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (σ : K →+* ℂ) (P : Out.PolAV (Sp R)) (P₀ : Out.PolAV (Sp K)) (φ : P₀.A.left ⟶ P.A.left) (T₀ : PAT H (Sp K)) (ψ : P₀.A ⟶ T₀.t.G), IsPolFibre (algebraMap R K) P P₀ φ → P.g = T₀.g → IsMonHom ψ → Surjective ψ.left → ∃ (T : PAT H (Sp R)) (_ : SABMap T₀.t T.t (spMap (algebraMap R K))), T.g = T₀.g := by sorry
