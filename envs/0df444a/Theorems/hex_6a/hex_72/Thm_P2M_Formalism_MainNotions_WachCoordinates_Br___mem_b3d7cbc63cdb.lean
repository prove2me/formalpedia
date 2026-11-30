-- Prove2me | Theorems.hex_6a.hex_72.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:03:58.411485+00:00
-- url     : https://prove2.me/theorems/6a725e15-8c59-5f98-a061-567dab2195ab
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br   mem b3d7cbc63cdb: P2 M Formalism Main Notions Wach Coordinates Br   mem b3d7cbc63cdb
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br   mem b3d7cbc63cdb construction uses the P2 M Formalism Main Notions Wach Coordinates Br   mem b3d7cbc63cdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L23-L30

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

theorem P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb {f : PowerSeries O} (hf : f ∈ PsM Bs) : Bs.φ f ∈ PsM Bs := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«φ_mem» := P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb
