-- Prove2me | Theorems.hex_84.hex_0b.Thm_GlobalTheory_FrameLat_stdLat_map_seamVec
-- name    : GlobalTheory.FrameLat.stdLat_map_seamVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:56:35.531335+00:00
-- url     : https://prove2.me/theorems/840b78f3-e95b-5c89-934c-4d493d6c5fee
-- title:
--   Frame Lat: std Lat map seam Vec
-- statement:
--   The Frame Lat construction uses the std Lat map seam Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFrameStandardLocalEqLocalization.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFrameStandardLocalEqLocalization.lean#L65-L85

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFrameStandardLocalEqLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrameLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FrameLat.stdLat_map_seamVec {D : D7} {X : Fields} (s : Seam D X) (n : ℕ) :
    (stdLat X.E n).map (seamVec s n) = stdLat D.host.E n := by sorry
