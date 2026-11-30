-- Prove2me | Theorems.hex_cd.hex_27.Thm_PIW_MassDataColumns_massCl_of_triv
-- name    : PIW.MassDataColumns.massCl_of_triv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:10:38.305739+00:00
-- url     : https://prove2.me/theorems/cd27d4f0-a260-44fa-b129-c706570be1d9
-- title:
--   Mass Data Columns: mass Cl of triv
-- statement:
--   The Mass Data Columns construction uses the mass Cl of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ClassCount.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ClassCount.lean#L13-L22

import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open MeasureTheory
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH

theorem PIW.MassDataColumns.massCl_of_triv {G : Type} [Group G] (Γ K : Subgroup G)
    [Finite (DoubleCoset.Quotient (Γ : Set G) (K : Set G))]
    (h : ∀ x : G, Γ ⊓ K.map (MulAut.conj x).toMonoidHom = ⊥) :
    massCl Γ K = Nat.card (DoubleCoset.Quotient (Γ : Set G) (K : Set G)) := by sorry
