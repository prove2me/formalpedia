-- Prove2me | Theorems.hex_80.hex_69.Thm_PositivityTheory_Rg_BcB_F_LemB_ConjugationUpperEntries_exists_root
-- name    : PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.exists_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:50.461894+00:00
-- url     : https://prove2.me/theorems/8069a0a5-c5ef-5dff-9590-1a6415578195
-- title:
--   Conjugation Upper Entries: exists root
-- statement:
--   The Conjugation Upper Entries construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L31-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L31-L72

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Definitions.hex_f3.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3c.hex_a6.Thm_GlobalTheory_MovedSplit_exists_root
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_SplitPlace_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Topology WithZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemB
open PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.exists_root {d : ℕ} (hd : Valued.v ((d : w.adicCompletion E)) < 1) (t : ℕ) (x : w.adicCompletion E)
    (hx : Valued.v x ≤ 1) : ∃ y : w.adicCompletion E, y ^ (d * t + 1) = 1 + d * x ^ (d * t + 1) := by sorry
