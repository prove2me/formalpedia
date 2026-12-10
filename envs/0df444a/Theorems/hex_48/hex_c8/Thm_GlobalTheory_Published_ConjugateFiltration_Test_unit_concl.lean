-- Prove2me | Theorems.hex_48.hex_c8.Thm_GlobalTheory_Published_ConjugateFiltration_Test_unit_concl
-- name    : GlobalTheory.Published.ConjugateFiltration.Test.unit_concl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:50:57.745126+00:00
-- url     : https://prove2.me/theorems/48c8ec7a-2a89-5c96-abea-349f8dab135f
-- title:
--   Test: unit concl
-- statement:
--   The Test construction uses the unit concl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L90-L98

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_1b.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration_a8c1ce949d0820db
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_unit_concl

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
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ConjugateFiltration GlobalTheory.Published.ConjugateFiltration.Test
variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (hR : (p : R) = 0)

theorem GlobalTheory.Published.ConjugateFiltration.Test.unit_concl (Φ : primDR (𝟙_ (Over (Sp R))) → primDR (𝟙_ (Over (Sp R)))) :
    (∃ N : Submodule R (primDR (𝟙_ (Over (Sp R)))), IsCompl (Submodule.span R (Set.range Φ)) N) ∧
    (∀ P : PrimeSpectrum R, Module.rankAtStalk (Submodule.span R (Set.range Φ)) P = 0) ∧
    ∀ (B : Over (Sp R)) [GrpObj B] (φ : HdR (𝟙_ (Over (Sp R))) →ₗ[R] HdR B →ₗ[R] R) x y, φ x y = 0 := by sorry
