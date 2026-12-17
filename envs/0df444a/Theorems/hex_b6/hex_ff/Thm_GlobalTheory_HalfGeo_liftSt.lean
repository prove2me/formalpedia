-- Prove2me | Theorems.hex_b6.hex_ff.Thm_GlobalTheory_HalfGeo_liftSt
-- name    : GlobalTheory.HalfGeo.liftSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:54.150578+00:00
-- url     : https://prove2.me/theorems/b6ff9419-4a9d-5843-8b77-3aa1e14336f9
-- title:
--   Half Geo: lift St
-- statement:
--   The Half Geo construction uses the lift St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingResult.lean#L16-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftingResult.lean#L16-L76

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_c1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResult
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HalfGeo

theorem GlobalTheory.HalfGeo.liftSt : LiftSt := by sorry
