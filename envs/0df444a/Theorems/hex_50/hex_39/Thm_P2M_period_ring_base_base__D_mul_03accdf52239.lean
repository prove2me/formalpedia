-- Prove2me | Theorems.hex_50.hex_39.Thm_P2M_period_ring_base_base__D_mul_03accdf52239
-- name    : P2M_period_ring_base_base__D_mul_03accdf52239
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:22:25.304399+00:00
-- url     : https://prove2.me/theorems/5039a230-b73f-5598-af23-76b5ae46e36f
-- title:
--   P2 M period ring base base  D mul 03accdf52239: P2 M period ring base base  D mul 03accdf52239
-- statement:
--   The P2 M period ring base base  D mul 03accdf52239 construction uses the P2 M period ring base base  D mul 03accdf52239 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L63-L67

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

theorem P2M_period_ring_base_base__D_mul_03accdf52239 : ∀ (g h : GQ l) x, σD (g * h) x = σD g (σD h x) := by sorry

alias «period_ring_base».«base_σD_mul» := P2M_period_ring_base_base__D_mul_03accdf52239
