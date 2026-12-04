-- Prove2me | Theorems.hex_7a.hex_78.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_v_det_eq_one
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.v_det_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:32.980685+00:00
-- url     : https://prove2.me/theorems/7a784e52-5b96-546c-96f0-77cb7fe93dfc
-- title:
--   Double Coset Lemmas: v det eq one
-- statement:
--   The Double Coset Lemmas construction uses the v det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L80-L89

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
variable {n : Type} [Fintype n] [DecidableEq n] {X Y : Matrix n n (Cv v)}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.v_det_eq_one (hX : IntM X) (hY : IntM Y) (h : SmM (X * Y - 1)) :
    Valued.v X.det = 1 ∧ Valued.v Y.det = 1 := by sorry
