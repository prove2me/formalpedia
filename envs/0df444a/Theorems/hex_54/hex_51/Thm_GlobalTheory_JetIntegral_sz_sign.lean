-- Prove2me | Theorems.hex_54.hex_51.Thm_GlobalTheory_JetIntegral_sz_sign
-- name    : GlobalTheory.JetIntegral.sz_sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:24.597833+00:00
-- url     : https://prove2.me/theorems/5451b32d-0da5-5567-bb7d-c0aee340a217
-- title:
--   Jet Integral: sz sign
-- statement:
--   The Jet Integral construction uses the sz sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L62-L69

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}

theorem GlobalTheory.JetIntegral.sz_sign (ε : ℤˣ) : Sz l lam 0 (((ε : ℤ) : ℂ)⁻¹) := by sorry
