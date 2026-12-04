-- Prove2me | Theorems.hex_84.hex_cd.Thm_GlobalTheory_UnipVol_relIndex_prime_pow
-- name    : GlobalTheory.UnipVol.relIndex_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:12.157451+00:00
-- url     : https://prove2.me/theorems/84cd4b85-0bb9-59d0-be1c-630091f13ceb
-- title:
--   Unip Vol: rel Index prime pow
-- statement:
--   The Unip Vol construction uses the rel Index prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L213-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L213-L221

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnipVol.relIndex_prime_pow {n c : ℕ} {Λ : Submodule (𝓞 E) (Sp E (n + c))} {p : ℕ} (hp : p.Prime)
    (hdiv : ∀ m : ℕ, m.Coprime p → ∀ x, m • x ∈ Λ → x ∈ Λ) {C : Subgroup (Sp E (n + c) ≃ₗ[E] Sp E (n + c))}
    (hC : C ≤ Loc.N1 E n c) (h0 : (Loc.N1 E n c ⊓ stabL E _ Λ).relIndex C ≠ 0) :
    ∃ k, (Loc.N1 E n c ⊓ stabL E _ Λ).relIndex C = p ^ k := by sorry
