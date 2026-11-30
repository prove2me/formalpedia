-- Prove2me | Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_TwConjAt_twI_conj
-- name    : Formalism.MainNotions.TwConjAt.twI_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:38:58.394871+00:00
-- url     : https://prove2.me/theorems/b1af5431-87d9-4716-832b-ab072922ed4f
-- title:
--   Tw Conj At: tw I conj
-- statement:
--   The Tw Conj At construction uses the tw I conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L215-L217

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.TwConjAt.twI_conj {D : D7} {C : NChoice D} (h : TwConjAt D C) (w : D.what₂.places.Pl)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : C.twI (D.what₂.places.conj w) = C.twI w := by sorry
