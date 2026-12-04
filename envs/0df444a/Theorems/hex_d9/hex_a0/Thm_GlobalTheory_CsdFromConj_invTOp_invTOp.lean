-- Prove2me | Theorems.hex_d9.hex_a0.Thm_GlobalTheory_CsdFromConj_invTOp_invTOp
-- name    : GlobalTheory.CsdFromConj.invTOp_invTOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:05.86102+00:00
-- url     : https://prove2.me/theorems/d9a0c34f-fa16-5ce2-a8f0-b7eaad7d1d39
-- title:
--   Csd From Conj: inv TOp inv TOp
-- statement:
--   The Csd From Conj construction uses the inv TOp inv TOp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L13-L23

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConjSelfDualOfInvTransposeIsoCmConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.CsdFromConj
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.CsdFromConj.invTOp_invTOp (o : Op L a) : invTOp (invTOp o) = o := by sorry
