-- Prove2me | Theorems.hex_c0.hex_00.Thm_GlobalTheory_ColRows_exists_isFrames
-- name    : GlobalTheory.ColRows.exists_isFrames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:27:15.206265+00:00
-- url     : https://prove2.me/theorems/c000d59a-1656-592f-a8e0-03d6446019bc
-- title:
--   Col Rows: exists is Frames
-- statement:
--   The Col Rows construction uses the exists is Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFrameOfPosDef.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvFrameOfPosDef.lean#L22-L25

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFrameOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColRows

theorem GlobalTheory.ColRows.exists_isFrames (K : Type) [Field K] [NumberField K] [StarRing K] (Bs : DefBase K) (Df : DefSide Bs)
    (h : ∀ v : InfinitePlace K, ((Df.HV Bs.μ0).map v.embedding).PosDef) : ∃ X0, IsFrames Df X0 := by sorry
