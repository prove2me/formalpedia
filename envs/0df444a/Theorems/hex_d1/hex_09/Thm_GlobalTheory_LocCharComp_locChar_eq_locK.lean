-- Prove2me | Theorems.hex_d1.hex_09.Thm_GlobalTheory_LocCharComp_locChar_eq_locK
-- name    : GlobalTheory.LocCharComp.locChar_eq_locK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:41:22.304165+00:00
-- url     : https://prove2.me/theorems/d109d24b-fd7c-5a39-89c6-4a46ceda5de4
-- title:
--   Loc Char Comp: loc Char eq loc K
-- statement:
--   The Loc Char Comp construction uses the loc Char eq loc K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalCharEqHeckeCharLocalComponentOfValues.lean#L131-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalCharEqHeckeCharLocalComponentOfValues.lean#L131-L181

import Mathlib
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory GlobalTheory.LocCharComp

theorem GlobalTheory.LocCharComp.locChar_eq_locK : ∀ (E K : Type) [Field E] [NumberField E] [Field K] (σ : K →+* ℂ) (P : HeightOneSpectrum (𝓞 E)) (ψ : Formalism.L2.Host.HChar E) (cq : K) (t : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ), ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → (∀ q : Eˣ, (q : E) = ((Ideal.absNorm P.asIdeal : ℕ) : E) → σ cq = ((ψ.locK P q : ℂˣ) : ℂ)) → (∀ (x : Eˣ) (y : 𝓞 E) (c : (𝓞 E ⧸ P.asIdeal)ˣ), (x : E) = (y : E) → (c : 𝓞 E ⧸ P.asIdeal) = Ideal.Quotient.mk P.asIdeal y → σ ((t c : Kˣ) : K) = ((ψ.locK P x : ℂˣ) : ℂ)) → ∀ a : Eˣ, σ (LocE.locChar (Formalism.L2.Col.qOf P) cq t (a : E)) = ((ψ.locK P a : ℂˣ) : ℂ) := by sorry
