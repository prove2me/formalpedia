-- Prove2me | Theorems.hex_54.hex_2f.Thm_GlobalTheory_OpenKernelLocallyConstant_isOpen_ker_and_isLocallyConstant
-- name    : GlobalTheory.OpenKernelLocallyConstant.isOpen_ker_and_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:27:50.956629+00:00
-- url     : https://prove2.me/theorems/542febd7-c935-51e6-be08-e2411eaae5f2
-- title:
--   Open Kernel Locally Constant: is Open ker and is Locally Constant
-- statement:
--   The Open Kernel Locally Constant construction uses the is Open ker and is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenKerAndIsLocallyConstant.lean#L5-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsOpenKerAndIsLocallyConstant.lean#L5-L38

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_ca.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenKerAndIsLocallyConstant
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OpenKernelLocallyConstant

theorem GlobalTheory.OpenKernelLocallyConstant.isOpen_ker_and_isLocallyConstant {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (C : Type) [Group C] (N : ℕ) (ψ : Formalism.ConjugateSelfDual.G ℚ Ω →* C) (hN : N ≠ 0)
    (hψ : UpperTheory.V.Af.KillsMu N ψ) :
    IsOpen (↑(MonoidHom.ker ψ) : Set (Formalism.ConjugateSelfDual.G ℚ Ω)) ∧
      IsLocallyConstant (⇑ψ : Formalism.ConjugateSelfDual.G ℚ Ω → C) := by sorry
