-- Prove2me | Theorems.hex_62.hex_56.Thm_CrossDiaZero_avoid_two
-- name    : CrossDiaZero.avoid_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:21.763479+00:00
-- url     : https://prove2.me/theorems/625673bb-b9c6-57c1-8b65-c69dc2a0cbed
-- title:
--   Cross Dia Zero: avoid two
-- statement:
--   The Cross Dia Zero construction uses the avoid two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L29-L39

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix

theorem CrossDiaZero.avoid_two {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (P Q : Ideal R)
    (M : Submodule R W) (x : W) (s t : R) (hs : s ∉ P) (ht : t ∉ Q) (hsx : s • x ∈ M) (htx : t • x ∈ M) :
    ∃ a : R, a ∉ P ∧ a ∉ Q ∧ a • x ∈ M := by sorry
