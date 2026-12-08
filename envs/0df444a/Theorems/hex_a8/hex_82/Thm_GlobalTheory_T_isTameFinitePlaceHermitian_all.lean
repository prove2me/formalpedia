-- Prove2me | Theorems.hex_a8.hex_82.Thm_GlobalTheory_T_isTameFinitePlaceHermitian_all
-- name    : GlobalTheory.T.isTameFinitePlaceHermitian_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:06:05.829469+00:00
-- url     : https://prove2.me/theorems/a882b84d-d430-5b8b-92f2-a2962bcb9fd0
-- title:
--   T: is Tame Finite Place Hermitian all
-- statement:
--   The T construction uses the is Tame Finite Place Hermitian all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsTameFinitePlaceHermitianAllStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsTameFinitePlaceHermitianAllStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_8d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isTameFinitePlaceHermitian_all : ∀ (D : D7) (v : Pl D), Tame D v := by sorry
