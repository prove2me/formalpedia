-- Prove2me | Theorems.hex_ba.hex_f9.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_intM_one
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.intM_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:58:20.831558+00:00
-- url     : https://prove2.me/theorems/baf9cc20-6ffb-5803-a21d-70647ee60cad
-- title:
--   Double Coset Lemmas: int M one
-- statement:
--   The Double Coset Lemmas construction uses the int M one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L77-L78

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

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.intM_one : IntM (1 : Matrix n n (Cv v)) := by sorry
