-- Prove2me | Theorems.hex_57.hex_38.Thm_Formalism_MainNotions_WachCoordinates_Br_Lam_mem
-- name    : Formalism.MainNotions.WachCoordinates.Br.Lam_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:42.654785+00:00
-- url     : https://prove2.me/theorems/5738b677-fbb6-5732-a3a6-e44a867880f5
-- title:
--   Br: Lam mem
-- statement:
--   The Br construction uses the Lam mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L37-L38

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

theorem Formalism.MainNotions.WachCoordinates.Br.Lam_mem (H : ℕ → ℕ) (ell : ℕ) : Formalism.ExponentWindows.abelian₂ Bs.p H ell ∈ PsM Bs := by sorry
