-- Prove2me | Theorems.hex_ad.hex_31.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_ne_zero_of_isUnifV
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.ne_zero_of_isUnifV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:13:38.340157+00:00
-- url     : https://prove2.me/theorems/ad31d5c6-9829-5959-acf4-bd4134446fcb
-- title:
--   Double Coset Lemmas: ne zero of is Unif V
-- statement:
--   The Double Coset Lemmas construction uses the ne zero of is Unif V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L38-L39

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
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
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.ne_zero_of_isUnifV {ϖ : Cv v} (h : IsUnifV K v ϖ) : ϖ ≠ 0 := by sorry
