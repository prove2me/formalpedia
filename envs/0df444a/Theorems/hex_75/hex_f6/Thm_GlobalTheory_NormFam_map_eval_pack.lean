-- Prove2me | Theorems.hex_75.hex_f6.Thm_GlobalTheory_NormFam_map_eval_pack
-- name    : GlobalTheory.NormFam.map_eval_pack
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:25:49.856609+00:00
-- url     : https://prove2.me/theorems/75f632aa-29a2-512d-be1b-4d7d2ae38f69
-- title:
--   Norm Fam: map eval pack
-- statement:
--   The Norm Fam construction uses the map eval pack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L261-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L261-L264

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
variable {A' R C σ J : Type} [CommRing A'] [CommRing R] [CommRing C] [Fintype σ] [Fintype J]

theorem GlobalTheory.NormFam.map_eval_pack (e : J → ℕ) (ℓ : J → σ → A') (f : A' →+* C) (T : σ → C) :
    Polynomial.map (MvPolynomial.eval₂Hom f T) (pack e ℓ) =
      ∑ j, Polynomial.monomial (e j) (∑ s, f (ℓ j s) * T s) := by sorry
