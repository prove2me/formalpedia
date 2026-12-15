-- Prove2me | Theorems.hex_87.hex_66.Thm_GlobalTheory_Published_ConjugateFiltration_Test_elliptic
-- name    : GlobalTheory.Published.ConjugateFiltration.Test.elliptic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:21:07.254133+00:00
-- url     : https://prove2.me/theorems/876642da-ca40-59a2-a328-a4c4af1f3f5f
-- title:
--   Test: elliptic
-- statement:
--   The Test construction uses the elliptic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L114-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L114-L129

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_1b.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration_a8c1ce949d0820db
import Theorems.hex_73.hex_6e.Thm_GlobalTheory_Published_AbelianDeRham_Test_elliptic
import Theorems.hex_78.hex_58.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_elliptic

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

theorem GlobalTheory.Published.ConjugateFiltration.Test.elliptic (H : ConjugateFiltration) (F : AbelianDeRham.Free) (k : Type) [Field k] (hk : (p : k) = 0)
    (W : WeierstrassCurve k) [W.IsElliptic] :
    (∀ P : PrimeSpectrum k, Module.rankAtStalk (conjDR p k hk (GlobalTheory.WeierstrassCurve.ellPolAV W).A) P = 1) ∧
    conjDR p k hk (GlobalTheory.WeierstrassCurve.ellPolAV W).A ≠ ⊥ ∧
    conjDR p k hk (GlobalTheory.WeierstrassCurve.ellPolAV W).A ≠ ⊤ := by sorry
