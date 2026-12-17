-- Prove2me | Theorems.hex_70.hex_11.Thm_GlobalTheory_Mean4O_Setup_Core_chg_some_eq_zero
-- name    : GlobalTheory.Mean4O.Setup.Core.chg_some_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:38:02.53993+00:00
-- url     : https://prove2.me/theorems/7011924d-325b-5eeb-baba-df01ed7e588e
-- title:
--   Core: chg some eq zero
-- statement:
--   The Core construction uses the chg some eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReferenceMetricMulDualEqOne.lean#L150-L156

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)
open GlobalTheory.Mean4O.Setup.Core
variable {O} (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ)
include h

theorem GlobalTheory.Mean4O.Setup.Core.chg_some_eq_zero {R : ℝ} (hR : 2 ≤ R) (u : D.what₂.Tau → Fin O.N → ℝ) {z : Pts (O.var c) σ}
    (hz : (O.Φ.C c).π (under z) ∈ genBd O.s.T.Z ∨ R ^ 3 ≤ O.met.r c σ z) : O.chg c (some R) u σ z = 0 := by sorry
