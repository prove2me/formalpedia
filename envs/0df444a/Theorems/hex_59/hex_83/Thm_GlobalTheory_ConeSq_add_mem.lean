-- Prove2me | Theorems.hex_59.hex_83.Thm_GlobalTheory_ConeSq_add_mem
-- name    : GlobalTheory.ConeSq.add_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:56:01.067108+00:00
-- url     : https://prove2.me/theorems/5983e25c-ecd4-533a-ae88-d55b547ba894
-- title:
--   Cone Sq: add mem
-- statement:
--   The Cone Sq construction uses the add mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L23-L27

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMargin
import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef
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

theorem GlobalTheory.ConeSq.add_mem {S : Finset (ι → ℤ)} {P Q : Matrix ι ι ℝ} (hP : P ∈ cone S) (hQ : Q ∈ cone S) :
    P + Q ∈ cone S := by sorry
