-- Prove2me | Theorems.hex_7d.hex_33.Thm_GlobalTheory_TrueGeo_BddFin_exists_denom
-- name    : GlobalTheory.TrueGeo.BddFin.exists_denom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:47:06.852866+00:00
-- url     : https://prove2.me/theorems/7d33df7f-dc71-5be1-9994-65b72f59269e
-- title:
--   Bdd Fin: exists denom
-- statement:
--   The Bdd Fin construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundAffine.lean#L18-L32

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.BddFin.exists_denom {O R K : Type} [CommRing O] [IsDomain O] [CommRing R] [CommRing K] (ρ : O →+* R) (ι : R →+* K)
    (h : K) (hgen : ∀ P : Ideal R, P.IsPrime → P.comap ρ = ⊥ → ∃ a ∉ P, ∃ b, ι a * h = ι b) :
    ∃ a : O, a ≠ 0 ∧ ∃ b, ι (ρ a) * h = ι b := by sorry
