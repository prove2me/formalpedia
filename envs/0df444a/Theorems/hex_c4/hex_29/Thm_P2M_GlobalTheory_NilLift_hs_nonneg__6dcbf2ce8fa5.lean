-- Prove2me | Theorems.hex_c4.hex_29.Thm_P2M_GlobalTheory_NilLift_hs_nonneg__6dcbf2ce8fa5
-- name    : P2M_GlobalTheory_NilLift_hs_nonneg__6dcbf2ce8fa5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:37.793142+00:00
-- url     : https://prove2.me/theorems/c429bbdf-b565-51d7-94b0-1a42069dd9fd
-- title:
--   P2 M Global Theory Nil Lift hs nonneg  6dcbf2ce8fa5: P2 M Global Theory Nil Lift hs nonneg  6dcbf2ce8fa5
-- statement:
--   The P2 M Global Theory Nil Lift hs nonneg  6dcbf2ce8fa5 construction uses the P2 M Global Theory Nil Lift hs nonneg  6dcbf2ce8fa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalLiftOfIsotropic.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalLiftOfIsotropic.lean#L24-L26

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_2b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalLiftOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NilLift
variable {n : ℕ}

theorem P2M_GlobalTheory_NilLift_hs_nonneg__6dcbf2ce8fa5 (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs M := by sorry

alias «GlobalTheory».«NilLift».«hs_nonneg'» := P2M_GlobalTheory_NilLift_hs_nonneg__6dcbf2ce8fa5
