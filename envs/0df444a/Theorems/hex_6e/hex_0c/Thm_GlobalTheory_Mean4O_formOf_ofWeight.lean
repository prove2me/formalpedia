-- Prove2me | Theorems.hex_6e.hex_0c.Thm_GlobalTheory_Mean4O_formOf_ofWeight
-- name    : GlobalTheory.Mean4O.formOf_ofWeight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:30:33.889065+00:00
-- url     : https://prove2.me/theorems/6e0c576b-6ea1-56aa-ba51-d47e3b34a159
-- title:
--   Mean4 O: form Of of Weight
-- statement:
--   The Mean4 O construction uses the form Of of Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgAtlasAtlasOf.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgAtlasAtlasOf.lean#L147-L153

import Mathlib
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}

theorem GlobalTheory.Mean4O.formOf_ofWeight {Z : ∀ σ, Set (Pts Y σ)} {r : ∀ σ, Pts Y σ → ℝ} {Om : ∀ σ, LocPot (Pts Y σ)}
    (h : ∀ σ, IsBd (atlasOf Y σ) (Z σ) (r σ) (Om σ)) {Δ : Y.Dv} {L : LB Y.X} {g : L.ι → Y.Fnˣ} (hL : Presents Δ L g)
    (φ : ∀ σ, Weight Y.str σ L) (hφ : ∀ σ, (φ σ).IsCInf) :
    (manIsOf Z r Om h).FormOf (fun (_ : Unit) σ => C.ofWeight Y σ Δ L g hL (φ σ)) (fun _ => 1) fun _ => (φ _).locPot := by sorry
