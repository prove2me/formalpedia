-- Prove2me | Theorems.hex_c8.hex_99.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_clopen_le
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.clopen_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:54:24.284536+00:00
-- url     : https://prove2.me/theorems/c899deda-43e3-5559-b333-101ebc0e7450
-- title:
--   Double Coset Lemmas: clopen le
-- statement:
--   The Double Coset Lemmas construction uses the clopen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocBox.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocBox.lean#L23-L25

import Definitions.hex_e9.hex_e6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocMeas
import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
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

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.clopen_le : IsClopen {x : Cv v | Valued.v x ≤ 1} := by sorry
