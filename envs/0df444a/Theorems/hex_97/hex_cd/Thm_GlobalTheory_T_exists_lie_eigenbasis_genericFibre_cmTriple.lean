-- Prove2me | Theorems.hex_97.hex_cd.Thm_GlobalTheory_T_exists_lie_eigenbasis_genericFibre_cmTriple
-- name    : GlobalTheory.T.exists_lie_eigenbasis_genericFibre_cmTriple
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:42.561484+00:00
-- url     : https://prove2.me/theorems/97cd184c-92b1-5c64-bebb-a25dcb287e90
-- title:
--   T: exists lie eigenbasis generic Fibre cm Triple
-- statement:
--   The T construction uses the exists lie eigenbasis generic Fibre cm Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsLieEigenbasisGenericFibreCmTripleStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsLieEigenbasisGenericFibreCmTripleStatement.lean#L12-L13

import Mathlib
import Definitions.hex_96.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieEigenbasisGenericFibreCmTriple
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ab.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieEigenbasisGenericFibreCmTripleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lie_eigenbasis_genericFibre_cmTriple : Out.SecTwistSt → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] (H : Host E) (K : Type) [Field K] [NumberField K] (T : PAT H (Sp (𝓞 K))) (oa : T.pol.OAct (𝓞 E)) (S : Set (E →+* ℂ)) (lab : (E →+* ℂ) → (E →+* K)) (ρ : 𝓞 K), oa.act = T.t.act.act → Function.Bijective lab → ρ ^ 2 = -(H.d : 𝓞 K) → (∀ t, t ∈ S ↔ lab t (H.rt : E) = (ρ : K)) → HasType H T.t.act ρ 1 0 → ∃ (x : KeyIn K) (φ : x.P.A.left ⟶ T.pol.A.left) (τ : Fin x.P.g ≃ S), IsFibreOf T.pol x (gmap K) φ ∧ x.P.g = Module.finrank ℚ E / 2 ∧ IsLieType T.pol oa x φ τ lab := by sorry
