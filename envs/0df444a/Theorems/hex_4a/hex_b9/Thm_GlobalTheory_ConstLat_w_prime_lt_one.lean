-- Prove2me | Theorems.hex_4a.hex_b9.Thm_GlobalTheory_ConstLat_w_prime_lt_one
-- name    : GlobalTheory.ConstLat.w_prime_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:12:03.382758+00:00
-- url     : https://prove2.me/theorems/4ab947a5-f659-5285-a41d-7f486cb9c063
-- title:
--   Const Lat: w prime lt one
-- statement:
--   The Const Lat construction uses the w prime lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBounds.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBounds.lean#L11-L20

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat

theorem GlobalTheory.ConstLat.w_prime_lt_one {F : Type} [Field F] [NumberField F] {p : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (hv : resP v = p) (e : Ext v) : e.w (p : AlgebraicClosure F) < 1 := by sorry
