-- Prove2me | Theorems.hex_74.hex_00.Thm_GlobalTheory_KerStd_HypCoord_orbMap_inj
-- name    : GlobalTheory.KerStd.HypCoord.orbMap_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:55:24.285823+00:00
-- url     : https://prove2.me/theorems/7400e4c5-064d-509d-bb87-fd9ccc0c6938
-- title:
--   Hyp Coord: orb Map inj
-- statement:
--   The Hyp Coord construction uses the orb Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesDual.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesDual.lean#L17-L22

import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDual
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord

theorem GlobalTheory.KerStd.HypCoord.orbMap_inj (D : D7) (p : ℕ) (z : OrbitPlaces.Pl D) {s s' : ZMod (nP D p)}
    (he : posPl D p z s.val = posPl D p z s'.val) : s = s' := by sorry
