-- Prove2me | Theorems.hex_ba.hex_dc.Thm_GlobalTheory_TrueGeo_SmallSec_real_norm
-- name    : GlobalTheory.TrueGeo.SmallSec.real_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:24.878962+00:00
-- url     : https://prove2.me/theorems/badcc893-1d86-524c-a690-538106520a5a
-- title:
--   Small Sec: real norm
-- statement:
--   The Small Sec construction uses the real norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L233-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L233-L248

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.SmallSec.real_norm {β P c T : ℝ} {τ k n : ℕ} (hn : 0 < n) (hT : 0 ≤ T)
    (e : T = β ^ 2 * (Real.exp (-(2 * k * n * c)) * P ^ k) ^ τ) :
    Real.exp (-(((τ * k * n : ℕ) : ℝ) * c)) * ((β ^ n) ^ 2 * P ^ (τ * k * n)) ^ (1 / (2 * (n : ℝ))) =
      Real.sqrt T := by sorry
