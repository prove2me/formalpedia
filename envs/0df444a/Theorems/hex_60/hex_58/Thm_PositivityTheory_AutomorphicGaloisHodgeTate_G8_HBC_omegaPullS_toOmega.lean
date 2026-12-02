-- Prove2me | Theorems.hex_60.hex_58.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_HBC_omegaPullS_toOmega
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.omegaPullS_toOmega
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T11:58:31.087492+00:00
-- url     : https://prove2.me/theorems/605884e5-e003-58e1-8418-924f1c0e3d35
-- title:
--   HBC: omega Pull S to Omega
-- statement:
--   The HBC construction uses the omega Pull S to Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/HodgeBC_map.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/HodgeBC_map.lean#L88-L95

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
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
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'} {X X' : Scheme.{0}}
  {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {g : X' ⟶ X}

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.omegaPullS_toOmega (hg : g ≫ s = s' ≫ spMap φ) (j : ℕ) (U : X.Opens) (x : OmU s U j) :
    (omegaPullS hg j).val.app (op U) ((toOmega s j).app (op U) x) =
      (toOmega s' j).app (op (g ⁻¹ᵁ U)) (formPullS hg U j x) := by sorry
