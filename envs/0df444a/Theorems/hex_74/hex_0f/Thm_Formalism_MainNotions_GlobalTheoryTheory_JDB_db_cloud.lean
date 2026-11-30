-- Prove2me | Theorems.hex_74.hex_0f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_cloud
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.db_cloud
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:58.743249+00:00
-- url     : https://prove2.me/theorems/740f4297-3334-5904-8622-da0a836dbd6a
-- title:
--   JDB: db cloud
-- statement:
--   The JDB construction uses the db cloud property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L738-L785
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L738-L785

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

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.db_cloud {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) :
    (∀ ρ i, i < D.R.k - 1 → 0 ≤ StandardLattice.vN D ρ i ∧ StandardLattice.vN D ρ i ≤ (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ))) ∧
    (∀ ρ i, i + 1 < D.R.k - 1 → StandardLattice.vN D ρ i - StandardLattice.vN D ρ (i + 1) = 4 * ((D.s.Del : ℚ) : ℝ)) ∧
    (∀ u ρ l, 1 ≤ l → l ≤ D.R.k - 2 →
      StandardLattice.uN D u ρ l = StandardLattice.vN D ρ (l - 1) - 1 / 2 ∨
        StandardLattice.uN D u ρ l = StandardLattice.vN D ρ (l - 1) - 1 / 2 - ((D.s.Del : ℚ) : ℝ)) ∧
    (∀ u ρ, ¬ StandardLattice.IsTop D ρ →
      (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ)) ≤ StandardLattice.uN D u ρ 0 - StandardLattice.vN D ρ 0 ∧
      StandardLattice.uN D u ρ 0 - StandardLattice.vN D ρ 0 ≤ 2 * D.R.k * (4 * ((D.s.Del : ℚ) : ℝ)) ∧
      StandardLattice.uN D u ρ (D.R.k - 1) = StandardLattice.vN D ρ (D.R.k - 2) - 1 / 2) := by sorry
