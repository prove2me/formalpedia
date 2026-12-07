-- Prove2me | Theorems.hex_b1.hex_ca.Thm_GlobalTheory_LeviHC_FactorMod_comm_of_mem_adjoin
-- name    : GlobalTheory.LeviHC.FactorMod.comm_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:35.766258+00:00
-- url     : https://prove2.me/theorems/b1ca4eb0-fab4-5116-8783-571037270b5b
-- title:
--   Factor Mod: comm of mem adjoin
-- statement:
--   The Factor Mod construction uses the comm of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingMonicOperatorPolynomials.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingMonicOperatorPolynomials.lean#L32-L37

import Mathlib
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFinite
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LeviHC
open Formalism.REAL (GlRel qdet)
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.FactorMod
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.LeviHC.FactorMod.comm_of_mem_adjoin {s : Set (Module.End ℂ M)} {f b : Module.End ℂ M} (hb : b ∈ Algebra.adjoin ℂ s)
    (h : ∀ g ∈ s, Commute f g) : Commute f b := by sorry
