-- Prove2me | Theorems.hex_64.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_GenIso_genMap_bijective_of_eq
-- name    : GlobalTheory.CompanionTheory.Ar.GenIso.genMap_bijective_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:50:54.259834+00:00
-- url     : https://prove2.me/theorems/6483f57a-14e5-547c-a85c-bd8d389eab69
-- title:
--   Gen Iso: gen Map bijective of eq
-- statement:
--   The Gen Iso construction uses the gen Map bijective of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericPointFieldIso.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericPointFieldIso.lean#L10-L18

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_ec.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericPointFieldIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenIso
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.GenIso.genMap_bijective_of_eq {X : Scheme.{0}} {K : Type} [Field K] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : IsCptGen η) (y : X) (hy : genPt η ⤳ y) (hyq : y = genPt η) :
    Function.Bijective (genMap η ⟨y, hy⟩) := by sorry
