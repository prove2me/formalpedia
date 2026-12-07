-- Prove2me | Theorems.hex_d6.hex_34.Thm_GlobalTheory_LeviHC_FactorMod_finMod_mono
-- name    : GlobalTheory.LeviHC.FactorMod.finMod_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:02.272145+00:00
-- url     : https://prove2.me/theorems/d6346129-cde2-56c5-b4e6-b40630e8296f
-- title:
--   Factor Mod: fin Mod mono
-- statement:
--   The Factor Mod construction uses the fin Mod mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingMonicOperatorPolynomials.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingMonicOperatorPolynomials.lean#L15-L30

import Mathlib
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFinite
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.LeviHC.FactorMod.finMod_mono {K₁ K₂ : Submodule ℂ M} (h : K₁ ≤ K₂) {A : Subalgebra ℂ (Module.End ℂ M)} {v : M}
    (hf : FinMod K₁ A v) : FinMod K₂ A v := by sorry
