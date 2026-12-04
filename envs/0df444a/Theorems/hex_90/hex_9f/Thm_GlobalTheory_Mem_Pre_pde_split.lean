-- Prove2me | Theorems.hex_90.hex_9f.Thm_GlobalTheory_Mem_Pre_pde_split
-- name    : GlobalTheory.Mem.Pre.pde_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:35:57.740864+00:00
-- url     : https://prove2.me/theorems/909f67e2-4625-564e-98cf-aa00141e42fa
-- title:
--   Pre: pde split
-- statement:
--   The Pre construction uses the pde split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AuxiliaryFrameNormalizedSpaces.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AuxiliaryFrameNormalizedSpaces.lean#L25-L32

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory.Mem.Pre
variable (B : Pre)

theorem GlobalTheory.Mem.Pre.pde_split :
    (Ideal.primesOver (Ideal.span {(B.host.pde : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E ∧
    (Ideal.primesOver (Ideal.span {(B.host.pde' : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E := by sorry
