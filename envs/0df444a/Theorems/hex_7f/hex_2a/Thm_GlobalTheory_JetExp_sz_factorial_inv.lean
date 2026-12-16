-- Prove2me | Theorems.hex_7f.hex_2a.Thm_GlobalTheory_JetExp_sz_factorial_inv
-- name    : GlobalTheory.JetExp.sz_factorial_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:20:19.259462+00:00
-- url     : https://prove2.me/theorems/7f2afa21-6009-57f6-a977-f9610d927897
-- title:
--   Jet Exp: sz factorial inv
-- statement:
--   The Jet Exp construction uses the sz factorial inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorialInvLe.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorialInvLe.lean#L52-L58

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_ee.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorialInvLe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD)
open GlobalTheory GlobalTheory.JetExp
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}

theorem GlobalTheory.JetExp.sz_factorial_inv (n : ℕ) : Sz l lam (n : ℝ) ((n.factorial : ℂ)⁻¹) := by sorry
