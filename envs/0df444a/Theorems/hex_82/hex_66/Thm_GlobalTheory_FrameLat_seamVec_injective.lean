-- Prove2me | Theorems.hex_82.hex_66.Thm_GlobalTheory_FrameLat_seamVec_injective
-- name    : GlobalTheory.FrameLat.seamVec_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:56:02.305219+00:00
-- url     : https://prove2.me/theorems/82669c89-4e25-5f79-8c27-c968dd5ce724
-- title:
--   Frame Lat: seam Vec injective
-- statement:
--   The Frame Lat construction uses the seam Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFrameStandardLocalEqLocalization.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFrameStandardLocalEqLocalization.lean#L24-L27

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

theorem GlobalTheory.FrameLat.seamVec_injective {D : D7} {X : Fields} (s : Seam D X) (n : ℕ) : Function.Injective (seamVec s n) := by sorry
