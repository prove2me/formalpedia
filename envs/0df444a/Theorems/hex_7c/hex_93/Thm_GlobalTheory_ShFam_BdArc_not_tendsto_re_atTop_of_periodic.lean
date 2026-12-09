-- Prove2me | Theorems.hex_7c.hex_93.Thm_GlobalTheory_ShFam_BdArc_not_tendsto_re_atTop_of_periodic
-- name    : GlobalTheory.ShFam.BdArc.not_tendsto_re_atTop_of_periodic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:45:22.145838+00:00
-- url     : https://prove2.me/theorems/7c936e04-a5eb-57f4-9338-5de53ed01bd8
-- title:
--   Bd Arc: not tendsto re at Top of periodic
-- statement:
--   The Bd Arc construction uses the not tendsto re at Top of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeromorphicGermVanishesOfPeriodicExpModulus.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeromorphicGermVanishesOfPeriodicExpModulus.lean#L41-L73

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_ca.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeromorphicGermVanishesOfPeriodicExpModulus
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc

theorem GlobalTheory.ShFam.BdArc.not_tendsto_re_atTop_of_periodic {L : ℂ → ℂ} {T M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ L {w | T < w.im}) (hper : ∀ w : ℂ, T < w.im → L (w + M) = L w) :
    ¬ Tendsto (fun w => (L w).re) imTop atTop := by sorry
