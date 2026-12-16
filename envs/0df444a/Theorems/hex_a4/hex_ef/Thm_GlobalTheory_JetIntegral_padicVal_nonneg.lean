-- Prove2me | Theorems.hex_a4.hex_ef.Thm_GlobalTheory_JetIntegral_padicVal_nonneg
-- name    : GlobalTheory.JetIntegral.padicVal_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:17.114919+00:00
-- url     : https://prove2.me/theorems/a4efac80-a3f9-507c-aeb6-5e3ed212cdb9
-- title:
--   Jet Integral: padic Val nonneg
-- statement:
--   The Jet Integral construction uses the padic Val nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L99-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L99-L112

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD)
open GlobalTheory GlobalTheory.JetIntegral

theorem GlobalTheory.JetIntegral.padicVal_nonneg {E : Type} [Field E] [NumberField E] (l : ℕ) [Fact l.Prime] (z : ClassGroup (OF E) → ℚ)
    (C : ClassGroup (OF E)) :
    0 ≤ padicValRat l ((l : ℚ) ^ cE_vp l z * (z C / 2 ^ Module.finrank ℚ (maximalRealSubfield E))) := by sorry
