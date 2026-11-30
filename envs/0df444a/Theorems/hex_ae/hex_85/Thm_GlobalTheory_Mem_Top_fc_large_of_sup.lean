-- Prove2me | Theorems.hex_ae.hex_85.Thm_GlobalTheory_Mem_Top_fc_large_of_sup
-- name    : GlobalTheory.Mem.Top.fc_large_of_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:24.160825+00:00
-- url     : https://prove2.me/theorems/ae85cd21-ea91-4e30-bc3f-718873a184b9
-- title:
--   Top: fc large of sup
-- statement:
--   The Top construction uses the fc large of sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FcLargeOfSup.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FcLargeOfSup.lean#L8-L12

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_6d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FcLargeOfSup
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_bb.hex_b3.Thm_GlobalTheory_EX_fc_large_of_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top

theorem GlobalTheory.Mem.Top.fc_large_of_sup {C : FC} {K K' : TransportedAlt} {CH : ℝ} (h : C.Large (K.sup K') CH) : C.Large K CH ∧ C.Large K' CH := by sorry
