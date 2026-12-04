-- Prove2me | Theorems.hex_a6.hex_6c.Thm_GlobalTheory_UnipVol_stab_fwd
-- name    : GlobalTheory.UnipVol.stab_fwd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:54:15.596083+00:00
-- url     : https://prove2.me/theorems/a66c3b8c-f06d-532c-8640-682b567ac4e2
-- title:
--   Unip Vol: stab fwd
-- statement:
--   The Unip Vol construction uses the stab fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L188-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L188-L202

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.UnipVol.stab_fwd {n c : ℕ} {Λ : Submodule (𝓞 E) (Sp E (n + c))} {m : ℕ}
    (hdiv : ∀ x, m • x ∈ Λ → x ∈ Λ) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ Loc.N1 E n c) (hm : g ^ m ∈ stabL E _ Λ) : ∀ x ∈ Λ, g x ∈ Λ := by sorry
