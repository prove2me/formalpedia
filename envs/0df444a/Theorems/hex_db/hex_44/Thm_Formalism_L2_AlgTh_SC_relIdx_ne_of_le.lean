-- Prove2me | Theorems.hex_db.hex_44.Thm_Formalism_L2_AlgTh_SC_relIdx_ne_of_le
-- name    : Formalism.L2.AlgTh.SC.relIdx_ne_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:47:59.406921+00:00
-- url     : https://prove2.me/theorems/db447d38-aa8e-5a6e-bbc1-a3bb46801fa4
-- title:
--   SC: rel Idx ne of le
-- statement:
--   The SC construction uses the rel Idx ne of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/ScalarConst.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/ScalarConst.lean#L45-L50

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]

theorem Formalism.L2.AlgTh.SC.relIdx_ne_of_le {V : Type*} [AddCommGroup V] {A B L : AddSubgroup V} (h : A ≤ B)
    (hA : relIdx A L ≠ 0) : relIdx B L ≠ 0 := by sorry
