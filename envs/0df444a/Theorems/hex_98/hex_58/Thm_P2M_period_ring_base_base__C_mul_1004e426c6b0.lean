-- Prove2me | Theorems.hex_98.hex_58.Thm_P2M_period_ring_base_base__C_mul_1004e426c6b0
-- name    : P2M_period_ring_base_base__C_mul_1004e426c6b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:22:37.817209+00:00
-- url     : https://prove2.me/theorems/9858640a-d240-5774-9ed2-6422b2d7dc9d
-- title:
--   P2 M period ring base base  C mul 1004e426c6b0: P2 M period ring base base  C mul 1004e426c6b0
-- statement:
--   The P2 M period ring base base  C mul 1004e426c6b0 construction uses the P2 M period ring base base  C mul 1004e426c6b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L75-L79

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
open BaseB
variable (l : ℕ) [Fact l.Prime]

theorem P2M_period_ring_base_base__C_mul_1004e426c6b0 : ∀ (g h : GQ l) x, σC (g * h) x = σC g (σC h x) := by sorry

alias «period_ring_base».«base_σC_mul» := P2M_period_ring_base_base__C_mul_1004e426c6b0
