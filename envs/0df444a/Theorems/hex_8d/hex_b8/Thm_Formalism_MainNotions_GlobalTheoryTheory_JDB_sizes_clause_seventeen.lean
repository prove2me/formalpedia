-- Prove2me | Theorems.hex_8d.hex_b8.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_sizes_clause_seventeen
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_seventeen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:50.049558+00:00
-- url     : https://prove2.me/theorems/8db8296b-6e36-5681-a31b-406ed7559f00
-- title:
--   JDB: sizes clause seventeen
-- statement:
--   The JDB construction uses the sizes clause seventeen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L664-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L664-L716

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_seventeen {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    Real.pi ≤ D.host.v ∧ Real.log D.host.v ≤ L.sc.L ∧
    (D.R.f : ℝ) ≤ L.sc.x ^ (max 5 (P.CYL + 1)) ∧ (D.R.m : ℝ) ^ 2 * L.sc.L ≤ D.R.k ∧
    (D.R.k : ℝ) ≤ L.sc.x ^ (max 5 (P.CYL + 1)) ∧
    (∀ i : Fin 2, ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ) ∧
      Real.log (D.host.g i : ℝ) ≤ max 5 (P.CYL + 1) * L.sc.L) ∧
    1 ≤ ((D.s.Del : ℚ) : ℝ) := by sorry
