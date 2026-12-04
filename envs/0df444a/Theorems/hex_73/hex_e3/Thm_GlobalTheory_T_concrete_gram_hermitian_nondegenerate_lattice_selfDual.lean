-- Prove2me | Theorems.hex_73.hex_e3.Thm_GlobalTheory_T_concrete_gram_hermitian_nondegenerate_lattice_selfDual
-- name    : GlobalTheory.T.concrete_gram_hermitian_nondegenerate_lattice_selfDual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:39:36.548155+00:00
-- url     : https://prove2.me/theorems/73e3fe18-a230-5727-bc79-825670b6ec57
-- title:
--   T: concrete gram hermitian nondegenerate lattice self Dual
-- statement:
--   The T construction uses the concrete gram hermitian nondegenerate lattice self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConcreteGramHermitianNondegenerateLatticeSelfDuaStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConcreteGramHermitianNondegenerateLatticeSelfDuaStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ee.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConcreteGramHermitianNondegenerateLatticeSelfDua
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_4d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConcreteGramHermitianNondegenerateLatticeSelfDuaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.concrete_gram_hermitian_nondegenerate_lattice_selfDual : ∀ (D : D7) (X : HidaSetting D), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND D.sp.cm.sig (Jc X) ∧ GlobalTheory.SgGlob.SelfDual (D.sp.cm.sig : D.host.E →+* D.host.E) (Jc X) (Lc X) := by sorry
