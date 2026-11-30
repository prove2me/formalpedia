-- Prove2me | Theorems.hex_a1.hex_b0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassesDoubleCosets_CosetMass_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets.CosetMass.unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:08.570609+00:00
-- url     : https://prove2.me/theorems/a1b0bffc-b0c3-590d-bbb3-cabe70b8c228
-- title:
--   Coset Mass: unique
-- statement:
--   The Coset Mass construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ClassesDoubleCosets.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ClassesDoubleCosets.lean#L42-L47

import Mathlib
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.ClassesDoubleCosets.CosetMass.unique {G : Type} [Group G] {Γ K : Subgroup G} {m m' : ℝ}
    (h : CosetMass Γ K m) (h' : CosetMass Γ K m') : m = m' := by sorry
