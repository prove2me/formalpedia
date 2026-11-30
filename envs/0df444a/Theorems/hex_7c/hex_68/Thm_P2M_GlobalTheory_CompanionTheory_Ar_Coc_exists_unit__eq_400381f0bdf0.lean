-- Prove2me | Theorems.hex_7c.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_exists_unit__eq_400381f0bdf0
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Coc_exists_unit__eq_400381f0bdf0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:47.293439+00:00
-- url     : https://prove2.me/theorems/7c68192e-4a62-5cd2-8c32-096545fc4cce
-- title:
--   P2 M Global Theory Companion Theory Ar Coc exists unit  eq 400381f0bdf0: P2 M Global Theory Companion Theory Ar Coc exists unit  eq 400381f0bdf0
-- statement:
--   The P2 M Global Theory Companion Theory Ar Coc exists unit  eq 400381f0bdf0 construction uses the P2 M Global Theory Companion Theory Ar Coc exists unit  eq 400381f0bdf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetSectionValueOnChart.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JetSectionValueOnChart.lean#L12-L14

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_85.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetSectionValueOnChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc

theorem P2M_GlobalTheory_CompanionTheory_Ar_Coc_exists_unit__eq_400381f0bdf0 {A : Type} [CommRing A] (u : Γ(Sp A, ⊤)ˣ) : ∃ e : Aˣ, unitΓ e = u := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Coc».«exists_unitΓ_eq» := P2M_GlobalTheory_CompanionTheory_Ar_Coc_exists_unit__eq_400381f0bdf0
