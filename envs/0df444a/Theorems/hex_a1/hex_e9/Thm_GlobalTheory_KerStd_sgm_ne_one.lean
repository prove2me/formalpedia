-- Prove2me | Theorems.hex_a1.hex_e9.Thm_GlobalTheory_KerStd_sgm_ne_one
-- name    : GlobalTheory.KerStd.sgm_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:01.163294+00:00
-- url     : https://prove2.me/theorems/a1e92698-771c-557f-a5d5-abd22f2bbedf
-- title:
--   Ker Std: sgm ne one
-- statement:
--   The Ker Std construction uses the sgm ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PartnerPlaceInvolutiveNormConjEq.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PartnerPlaceInvolutiveNormConjEq.lean#L28-L31

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_e5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.InertCompare GlobalTheory.Proof.IdempotentLatticeSequence

theorem GlobalTheory.KerStd.sgm_ne_one (D : D7) : sgm D ≠ 1 := by sorry
