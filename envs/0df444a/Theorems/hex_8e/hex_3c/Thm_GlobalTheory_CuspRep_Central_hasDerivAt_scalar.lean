-- Prove2me | Theorems.hex_8e.hex_3c.Thm_GlobalTheory_CuspRep_Central_hasDerivAt_scalar
-- name    : GlobalTheory.CuspRep.Central.hasDerivAt_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:14:57.381546+00:00
-- url     : https://prove2.me/theorems/8e3c97e1-724a-5702-8290-b7505d8e3fd1
-- title:
--   Central: has Deriv At scalar
-- statement:
--   The Central construction uses the has Deriv At scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L98-L113

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Central.hasDerivAt_scalar (z : Cinf E) (ψ : Sm E a) (g : GA E a) :
    HasDerivAt (fun t : ℝ => ψ.1 (g * GeneralLinearGroup.scalar (Fin a) (infId E (expU (t • z)))))
      (lieD (scL a z) ψ.1 g) 0 := by sorry
