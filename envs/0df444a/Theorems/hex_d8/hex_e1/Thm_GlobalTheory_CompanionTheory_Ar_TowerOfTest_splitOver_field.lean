-- Prove2me | Theorems.hex_d8.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_splitOver_field
-- name    : GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:35.378956+00:00
-- url     : https://prove2.me/theorems/d8e12140-b221-55e0-80f6-174f0240c509
-- title:
--   Tower Of Test: split Over field
-- statement:
--   The Tower Of Test construction uses the split Over field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L45-L60

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi

theorem GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_field (F K : Type) [Field F] [Field K] (j : F →+* K) :
    SplitOver (Spec.map (CommRingCat.ofHom j)) (RingHom.id F) ↔ ∀ a : K, IsAlgebraic ℤ a → a ∈ j.range := by sorry
