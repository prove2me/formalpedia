-- Prove2me | Theorems.hex_6b.hex_08.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_det_blocks
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.det_blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:29:40.199392+00:00
-- url     : https://prove2.me/theorems/6b080361-e8dd-5119-ab7e-3fae6fa8513f
-- title:
--   Double Coset Lemmas: det blocks
-- statement:
--   The Double Coset Lemmas construction uses the det blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocSets.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocSets.lean#L25-L37

import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
import Definitions.hex_bb.hex_35.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocCount
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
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
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.det_blocks {r c : ℕ} {x : Matrix (Fin (r + c)) (Fin (r + c)) (Cv v)} (hx : IntM x)
    (h : SmM (bDA x)) : Valued.v (x.det - (bAA x).det * (bDD x).det) < 1 := by sorry
