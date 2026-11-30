-- Prove2me | Theorems.hex_bd.hex_4b.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br__it_mem_06e996a23a52
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br__it_mem_06e996a23a52
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:51.811432+00:00
-- url     : https://prove2.me/theorems/bd4b6be0-5fff-59c6-b830-e9dcdf60bc2a
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br  it mem 06e996a23a52: P2 M Formalism Main Notions Wach Coordinates Br  it mem 06e996a23a52
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br  it mem 06e996a23a52 construction uses the P2 M Formalism Main Notions Wach Coordinates Br  it mem 06e996a23a52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L32-L35

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br__it_mem_06e996a23a52 (k : ℕ) {f : PowerSeries O} (hf : f ∈ PsM Bs) : (⇑Bs.φ)^[k] f ∈ PsM Bs := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«φit_mem» := P2M_Formalism_MainNotions_WachCoordinates_Br__it_mem_06e996a23a52
