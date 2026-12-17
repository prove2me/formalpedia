-- Prove2me | Theorems.hex_6e.hex_05.Thm_GlobalTheory_GrassComp_chernRoots_monomial_isHomogeneous
-- name    : GlobalTheory.GrassComp.chernRoots_monomial_isHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:25.92873+00:00
-- url     : https://prove2.me/theorems/6e05e3c4-08de-51cd-a374-a799cd3ca45c
-- title:
--   Grass Comp: chern Roots monomial is Homogeneous
-- statement:
--   The Grass Comp construction uses the chern Roots monomial is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomogeneousComponentChernClassesOfRoots.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomogeneousComponentChernClassesOfRoots.lean#L16-L22

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_77.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRoots
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassComp

theorem GlobalTheory.GrassComp.chernRoots_monomial_isHomogeneous {ι : Type} (m : ι → ℕ) (s : (ι × ℕ) →₀ ℕ) (c : ℝ) :
    (chernRoots m (monomial s c)).IsHomogeneous (Finsupp.weight Prod.snd s) := by sorry
