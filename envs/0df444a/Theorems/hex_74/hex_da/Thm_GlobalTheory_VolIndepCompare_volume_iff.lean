-- Prove2me | Theorems.hex_74.hex_da.Thm_GlobalTheory_VolIndepCompare_volume_iff
-- name    : GlobalTheory.VolIndepCompare.volume_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:20:49.152033+00:00
-- url     : https://prove2.me/theorems/74da39cd-a486-5c22-951a-d61ff4df5aa4
-- title:
--   Vol Indep Compare: volume iff
-- statement:
--   The Vol Indep Compare construction uses the volume iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFundamentalDomainIffImageHA.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFundamentalDomainIffImageHA.lean#L97-L102

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolIndepCompare
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct

theorem GlobalTheory.VolIndepCompare.volume_iff (D : D7) : GlobalTheory.IndefiniteRowSideFullHecke.SignatureLatticeIndependence.VolumeInvariance D ↔ GlobalTheory.IndefiniteRowSideFullHecke.IsometryTransportFrames.VolEqOfIsometric D := by sorry
