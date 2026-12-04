-- Prove2me | Theorems.hex_84.hex_19.Thm_GlobalTheory_ColClassNumber_idx_pos
-- name    : GlobalTheory.ColClassNumber.idx_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:40.899601+00:00
-- url     : https://prove2.me/theorems/84197304-a7cf-5650-860a-b4a921a8b83c
-- title:
--   Col Class Number: idx pos
-- statement:
--   The Col Class Number construction uses the idx pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MassSelfDualLatticeFirstSpaceEq.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MassSelfDualLatticeFirstSpaceEq.lean#L84-L91

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_5f.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ColumnStabiliser
import Definitions.hex_50.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DoubleCosetCount
import Definitions.hex_d3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdOfLandherrHasse
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CosetGroupEquiv
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerGroupMap
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassSelfDualLatticeFirstSpaceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColClassNumber
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.ColClassNumber.idx_pos (D : D7) : 0 < idxPi D (D.host.g 0) (D.host.g 1) := by sorry
