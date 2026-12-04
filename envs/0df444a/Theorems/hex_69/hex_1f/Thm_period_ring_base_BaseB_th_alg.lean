-- Prove2me | Theorems.hex_69.hex_1f.Thm_period_ring_base_BaseB_th_alg
-- name    : period_ring_base.BaseB.th_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:22:33.186988+00:00
-- url     : https://prove2.me/theorems/691fb7cc-df59-5ae6-961b-95a9eaea5038
-- title:
--   Base B: th alg
-- statement:
--   The Base B construction uses the th alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L20-L24

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open period_ring_base.BaseB
variable {l : ℕ} [Fact l.Prime]

theorem period_ring_base.BaseB.th_alg (b : BdRp l) : th l (algebraMap (BdRp l) (BdR l) b) = θD l b := by sorry
