-- Prove2me | Theorems.hex_9f.hex_6a.Thm_GlobalTheory_ConstLat_w_prime_pow_le_w_nat
-- name    : GlobalTheory.ConstLat.w_prime_pow_le_w_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:55:49.422478+00:00
-- url     : https://prove2.me/theorems/9f6af598-433f-56b8-9d55-f7bd6256da93
-- title:
--   Const Lat: w prime pow le w nat
-- statement:
--   The Const Lat construction uses the w prime pow le w nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBounds.lean#L22-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationPowerBounds.lean#L22-L58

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

theorem GlobalTheory.ConstLat.w_prime_pow_le_w_nat {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 F)}
    (hv : resP v = p) (e : Ext v) {n : ℕ} (hn : n ≠ 0) :
    e.w (p : AlgebraicClosure F) ^ n ≤ e.w (n : AlgebraicClosure F) := by sorry
