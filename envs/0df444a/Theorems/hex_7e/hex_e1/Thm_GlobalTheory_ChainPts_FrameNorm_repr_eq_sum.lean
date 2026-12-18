-- Prove2me | Theorems.hex_7e.hex_e1.Thm_GlobalTheory_ChainPts_FrameNorm_repr_eq_sum
-- name    : GlobalTheory.ChainPts.FrameNorm.repr_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:53:28.327766+00:00
-- url     : https://prove2.me/theorems/7ee1e495-840d-51fb-9bbf-8974693964d2
-- title:
--   Frame Norm: repr eq sum
-- statement:
--   The Frame Norm construction uses the repr eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricCoefficientBound.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricCoefficientBound.lean#L15-L18

import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeOfClosedPoint
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.QCoh GlobalTheory.ChainPts GlobalTheory.ChainPts.PullHT
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Twist (resM resM_resM)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrameNorm
open GlobalTheory.VB (IsFrame)

theorem GlobalTheory.ChainPts.FrameNorm.repr_eq_sum {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (b b' : Module.Basis ι R M) (u : M) (m : ι) : b'.repr u m = ∑ l, b.repr u l * b'.repr (b l) m := by sorry
