-- Prove2me | Theorems.hex_6e.hex_b3.Thm_P2M_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range__ded3fd3b9abe
-- name    : P2M_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range__ded3fd3b9abe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:56.041678+00:00
-- url     : https://prove2.me/theorems/6eb37087-0ac3-5da0-b523-ea331a93b529
-- title:
--   P2 M Global Theory Norm Fam exists map eq of coeff mem range  ded3fd3b9abe: P2 M Global Theory Norm Fam exists map eq of coeff mem range  ded3fd3b9abe
-- statement:
--   The P2 M Global Theory Norm Fam exists map eq of coeff mem range  ded3fd3b9abe construction uses the P2 M Global Theory Norm Fam exists map eq of coeff mem range  ded3fd3b9abe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L232-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L232-L241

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
variable {σ R S : Type} [CommRing R] [CommRing S]

theorem P2M_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range__ded3fd3b9abe (f : R →+* S) (P : Polynomial (MvPolynomial σ S))
    (h : ∀ i m, ∃ r, f r = (P.coeff i).coeff m) :
    ∃ P₀ : Polynomial (MvPolynomial σ R), Polynomial.map (MvPolynomial.map f) P₀ = P := by sorry

alias «GlobalTheory».«NormFam».«exists_map_eq_of_coeff_mem_range'» := P2M_GlobalTheory_NormFam_exists_map_eq_of_coeff_mem_range__ded3fd3b9abe
