-- Prove2me | Theorems.hex_9f.hex_a8.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Pack_borel
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Pack.borel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:29:41.676484+00:00
-- url     : https://prove2.me/theorems/9fa844f2-5467-562f-ac28-f9f7766e04b6
-- title:
--   Pack: borel
-- statement:
--   The Pack construction uses the borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocSets.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocSets.lean#L58-L60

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
variable [MeasurableSpace (Cv v)] [BorelSpace (Cv v)] {μ : Measure (Cv v)}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Pack.borel (h : Pack μ) (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Cv v)) := by sorry
