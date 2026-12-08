-- Prove2me | Theorems.hex_83.hex_3a.Thm_GlobalTheory_SBFormInv_lact_mem_fullRk
-- name    : GlobalTheory.SBFormInv.lact_mem_fullRk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:11:36.767229+00:00
-- url     : https://prove2.me/theorems/833ad9d1-53b3-5320-b6e1-a2de1b09f758
-- title:
--   SBForm Inv: lact mem full Rk
-- statement:
--   The SBForm Inv construction uses the lact mem full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LactMemFullRk.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LactMemFullRk.lean#L34-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_3c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantFormZeroStatement
import Definitions.hex_4c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBruhatVanishesStatement
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemFullRk
import Theorems.hex_1a.hex_6b.Thm_GlobalTheory_FibreVanish_lact_mem_fullRk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.SBFormInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SBFormInv.lact_mem_fullRk {n d : ℕ} (ν : kˣ →* ℂˣ) (g : GL (Fin n) k) {Ψ : Matrix (Fin n) (Fin d) k → ℂ}
    (h : Ψ ∈ fullRk k n d) : lact ν g Ψ ∈ fullRk k n d := by sorry
