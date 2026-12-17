-- Prove2me | Theorems.hex_cf.hex_f0.Thm_GlobalTheory_GoodMetric_FibreAntisymm_antisymm_fibrePoint
-- name    : GlobalTheory.GoodMetric.FibreAntisymm.antisymm_fibrePoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:58.805469+00:00
-- url     : https://prove2.me/theorems/cff06adc-e52a-5696-97cf-223ca37da8b8
-- title:
--   Fibre Antisymm: antisymm fibre Point
-- statement:
--   The Fibre Antisymm construction uses the antisymm fibre Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AntisymmChernRootsMulFibrePoint.lean#L61-L79

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FibreAntisymm
open GlobalTheory.GoodMetric

theorem GlobalTheory.GoodMetric.FibreAntisymm.antisymm_fibrePoint (ι : Type) [Fintype ι] (m : ι → ℕ) : antisymm (fibrePoint m) = rootDiscr m := by sorry
