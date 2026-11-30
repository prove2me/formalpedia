-- Prove2me | Theorems.hex_4d.hex_70.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_phiIt_smul__7a3918f2bf42
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_phiIt_smul__7a3918f2bf42
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:55.940363+00:00
-- url     : https://prove2.me/theorems/4d700503-3683-591a-a93d-eff514e1646b
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br phi It smul  7a3918f2bf42: P2 M Formalism Main Notions Wach Coordinates Br phi It smul  7a3918f2bf42
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br phi It smul  7a3918f2bf42 construction uses the P2 M Formalism Main Notions Wach Coordinates Br phi It smul  7a3918f2bf42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L42-L48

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
variable (L : Formalism.ExponentWindows.E.Lat Bs n V)

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_phiIt_smul__7a3918f2bf42 (i : ZMod n) (k : ℕ) (a : PowerSeries O) (x : V) :
    L.phiIt i k (a • x) = (⇑Bs.φ)^[k] a • L.phiIt i k x := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«phiIt_smul'» := P2M_Formalism_MainNotions_WachCoordinates_Br_phiIt_smul__7a3918f2bf42
