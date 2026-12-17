-- Prove2me | Theorems.hex_b1.hex_61.Thm_GlobalTheory_LieSmooth_grSup_exists_form
-- name    : GlobalTheory.LieSmooth.grSup_exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:54:39.762174+00:00
-- url     : https://prove2.me/theorems/b1610857-9f63-5a5c-a601-a9d526da46f9
-- title:
--   Lie Smooth: gr Sup exists form
-- statement:
--   The Lie Smooth construction uses the gr Sup exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L51-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean#L51-L84

import Mathlib
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Definitions.hex_5f.hex_61.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_41.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.grSup_exists_form {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (L : Submodule (𝓞 K) V) {r : ℕ} (v : Fin r → V) (i : Fin r)
    (hL : L.FG) (hv : LinearIndependent K v) :
    ∃ f : V →ₗ[K] K, (∀ k, k ≤ i → f (v k) = if k = i then 1 else 0) ∧ ∀ x ∈ L, f x ∈ grIdeal L v i := by sorry
