-- Prove2me | Theorems.hex_ae.hex_29.Thm_Formalism_L2_linkEta_main
-- name    : Formalism.L2.linkEta_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:29.030986+00:00
-- url     : https://prove2.me/theorems/ae292e52-ffb0-5c2b-8b69-9e9959c0c1c6
-- title:
--   L2: link Eta main
-- statement:
--   The L2 construction uses the link Eta main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverMain.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverMain.lean#L17-L21

import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2

theorem Formalism.L2.linkEta_main {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement)
    (hfam : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (M : MtFam (Fm.D x i)) (_ : NormalizedLocalCompatibility (Fm.D x i) M),
      HeckeTied (Fm.D x i) M ∧ ∀ z : (Fm.D x i).host.E, (Fm.D x i).host.conj z = IsCMField.complexConj _ z) :
    Formalism.MainNotions.LinkEta Fm := by sorry
