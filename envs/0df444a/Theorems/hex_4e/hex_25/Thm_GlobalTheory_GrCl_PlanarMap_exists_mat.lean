-- Prove2me | Theorems.hex_4e.hex_25.Thm_GlobalTheory_GrCl_PlanarMap_exists_mat
-- name    : GlobalTheory.GrCl.PlanarMap.exists_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:27.107489+00:00
-- url     : https://prove2.me/theorems/4e25a693-d324-5fb7-9951-61d912f9e97b
-- title:
--   Planar Map: exists mat
-- statement:
--   The Planar Map construction uses the exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlanarOfDenseCarriers.lean#L36-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlanarOfDenseCarriers.lean#L36-L69

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsOfClosureInProjectiveSpace
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriers
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.PlanarMap
open GlobalTheory.FlagEmb (plE)
variable {N k : ℕ}

theorem GlobalTheory.GrCl.PlanarMap.exists_mat {K : Type} [Field K] (v : Fin k → Fin (N + 1) → K) (z : Fin (plN N k + 1) → K) (u : Kˣ)
    (hz : z = u • plk v id) (i : Fin (plN N k + 1)) (hi : z i = 1) :
    ∃ M M' : Matrix (Fin k) (Fin k) K, M' * M = 1 ∧
      (∀ a s, v a s = ∑ l, M a l * rowOf z (plE N k i) l s) ∧
      (∀ l s, rowOf z (plE N k i) l s = ∑ a, M' l a * v a s) ∧
      ∀ l l', rowOf z (plE N k i) l (plE N k i l') = if l = l' then 1 else 0 := by sorry
