-- Prove2me | Theorems.hex_be.hex_87.Thm_GlobalTheory_ConeSq_shift_mem
-- name    : GlobalTheory.ConeSq.shift_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:35.071165+00:00
-- url     : https://prove2.me/theorems/be872413-028b-5470-9988-dc3194483dd1
-- title:
--   Cone Sq: shift mem
-- statement:
--   The Cone Sq construction uses the shift mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L81-L94

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMargin
import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.ConeSq
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ConeSq.shift_mem (t : ℝ) (M : Matrix ι ι ℝ) (hM : ∀ a b, M a b = M b a)
    (hb : ∀ a b, |M a b| ≤ 4 * t) : t • bsum + M ∈ cone gens := by sorry
