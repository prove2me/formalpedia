-- Prove2me | Theorems.hex_7a.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_KerFF_one_comp_hom
-- name    : GlobalTheory.CompanionTheory.Ar.KerFF.one_comp_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:35:00.556627+00:00
-- url     : https://prove2.me/theorems/7a48315c-abda-52ad-bfef-e7b3884ab9b5
-- title:
--   Ker FF: one comp hom
-- statement:
--   The Ker FF construction uses the one comp hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlat.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFiniteFlat.lean#L46-L48

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasChartsOfForallIsAffineOpen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a0.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFiniteFlat
import Theorems.hex_f4.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_one_comp_hom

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open GlobalTheory.CompanionTheory.Ar.GR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.KerFF
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.KerFF.one_comp_hom {A B T : Over (Sp R)} [GrpObj A] [GrpObj B] (l : A ⟶ B) [IsMonHom l] :
    (1 : T ⟶ A) ≫ l = 1 := by sorry
