-- Prove2me | Theorems.hex_75.hex_33.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDD_mul
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.bDD_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:47.713205+00:00
-- url     : https://prove2.me/theorems/7533f057-4ef4-5106-804e-5e43f73ec29b
-- title:
--   Double Coset Lemmas: b DD mul
-- statement:
--   The Double Coset Lemmas construction uses the b DD mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L111-L112

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {F : Type} [Field F] {r d c e : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F)
  (y : Matrix (Fin (r + c)) (Fin (r + e)) F)

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.bDD_mul : bDD (x * y) = bDA x * bAD y + bDD x * bDD y := by sorry
