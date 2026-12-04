-- Prove2me | Theorems.hex_be.hex_a7.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Sp_step
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Sp.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:20.128349+00:00
-- url     : https://prove2.me/theorems/bea76984-1f3a-54ea-a9de-5cae8d9dd24c
-- title:
--   Sp: step
-- statement:
--   The Sp construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterUnit.lean#L42-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterUnit.lean#L42-L149

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsDedekindDomain NumberField
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
open GlobalTheory.CompanionTheory.Ipf.Val
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open CompanionTheory.D.Upq.DoubleCosetLemmas.Sp
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Sp.step {r m n : ℕ} (z : Matrix (Fin m) (Fin n) F) (i₁ : Fin m) (j₁ : Fin n)
    (h1 : z i₁ j₁ ≠ 0) (hn : ¬ ∃ j, Iso z i₁ j) :
    ∃ (k' : GL (Fin m) F) (k : GL (Fin n) F), ParMem w r k' ∧ ParMem w r k ∧
      (∀ i j, Iso z i j → Iso (k'.1 * z * k.1) i j) ∧
      ∃ i₀ j₀, (¬ ∃ j, Iso z i₀ j) ∧ Iso (k'.1 * z * k.1) i₀ j₀ := by sorry
