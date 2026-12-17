-- Prove2me | Theorems.hex_68.hex_a5.Thm_GlobalTheory_ConstLat_supN_le
-- name    : GlobalTheory.ConstLat.supN_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:34:31.159304+00:00
-- url     : https://prove2.me/theorems/68a573b0-c65b-543b-9ecc-93d82ac1d8de
-- title:
--   Const Lat: sup N le
-- statement:
--   The Const Lat construction uses the sup N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNonarchimedeanW.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNonarchimedeanW.lean#L27-L28

import Mathlib
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.WholeFlag
open GlobalTheory GlobalTheory.ConstLat
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem GlobalTheory.ConstLat.supN_le {n : ℕ} {x : Fin n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w (x i) ≤ r) : supN w x ≤ r := by sorry
