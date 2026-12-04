-- Prove2me | Theorems.hex_b3.hex_c2.Thm_GlobalTheory_CsdFromConj_invT_map
-- name    : GlobalTheory.CsdFromConj.invT_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:56.617302+00:00
-- url     : https://prove2.me/theorems/b3c2648b-7b0e-53cc-b23d-8cf11cba9025
-- title:
--   Csd From Conj: inv T map
-- statement:
--   The Csd From Conj construction uses the inv T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L25-L28

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConjSelfDualOfInvTransposeIsoCmConj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.CsdFromConj.invT_map {R : Type} [CommRing R] (c : R →+* R) (g : GL (Fin a) R) :
    invT a R (GeneralLinearGroup.map c g) = GeneralLinearGroup.map c (invT a R g) := by sorry
