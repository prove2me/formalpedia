-- Prove2me | Theorems.hex_5e.hex_be.Thm_GlobalTheory_LvT_StabOrder_prime_le_and_lt
-- name    : GlobalTheory.LvT.StabOrder.prime_le_and_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:57:53.817184+00:00
-- url     : https://prove2.me/theorems/5ebef12a-c00a-5a62-bd49-cc773735104c
-- title:
--   Stab Order: prime le and lt
-- statement:
--   The Stab Order construction uses the prime le and lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L44-L51

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}

theorem GlobalTheory.LvT.StabOrder.prime_le_and_lt (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) {n : ℕ} (hn : n ≤ R.N R.m)
    (Γ : Subgroup (UF F.E n)) [Finite Γ] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card Γ) :
    p ≤ 2 * F.f * R.N R.m + 1 ∧ 2 * F.f * R.N R.m + 1 < Pr.T u := by sorry
