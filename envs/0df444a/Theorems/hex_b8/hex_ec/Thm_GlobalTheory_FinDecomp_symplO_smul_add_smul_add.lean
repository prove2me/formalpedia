-- Prove2me | Theorems.hex_b8.hex_ec.Thm_GlobalTheory_FinDecomp_symplO_smul_add_smul_add
-- name    : GlobalTheory.FinDecomp.symplO_smul_add_smul_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:23:15.555265+00:00
-- url     : https://prove2.me/theorems/b8ec870e-f165-5f40-b8a2-fae7ef674f6a
-- title:
--   Fin Decomp: sympl O smul add smul add
-- statement:
--   The Fin Decomp construction uses the sympl O smul add smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOSmulAddSmulAdd.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOSmulAddSmulAdd.lean#L28-L32

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_03.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemicharacterSqEqOneOnHalfA
import Definitions.hex_79.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOSmulAddSmulAdd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField GlobalTheory.FinDecomp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinDecomp

theorem GlobalTheory.FinDecomp.symplO_smul_add_smul_add {D : D7} (S T : HSp D) (e : AE D) (x y : WO S T) :
    symplO S T (e • (x + y)) (cA D e • (x + y)) = symplO S T (e • x) (cA D e • x) + symplO S T (e • x) (cA D e • y) +
      (symplO S T (e • y) (cA D e • x) + symplO S T (e • y) (cA D e • y)) := by sorry
