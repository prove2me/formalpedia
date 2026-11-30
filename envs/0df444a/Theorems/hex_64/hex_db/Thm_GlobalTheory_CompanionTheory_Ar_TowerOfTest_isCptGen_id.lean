-- Prove2me | Theorems.hex_64.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_isCptGen_id
-- name    : GlobalTheory.CompanionTheory.Ar.TowerOfTest.isCptGen_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:52:08.311039+00:00
-- url     : https://prove2.me/theorems/64db0eab-9fa3-5ab5-b477-4bb05ca37b42
-- title:
--   Tower Of Test: is Cpt Gen id
-- statement:
--   The Tower Of Test construction uses the is Cpt Gen id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/SplitCompsOfIsTowerOf.lean#L38-L43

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

theorem GlobalTheory.CompanionTheory.Ar.TowerOfTest.isCptGen_id (K : Type) [Field K] : IsCptGen (𝟙 (Spec (CommRingCat.of K))) := by sorry
