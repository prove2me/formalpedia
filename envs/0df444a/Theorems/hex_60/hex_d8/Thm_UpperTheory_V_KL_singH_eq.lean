-- Prove2me | Theorems.hex_60.hex_d8.Thm_UpperTheory_V_KL_singH_eq
-- name    : UpperTheory.V.KL.singH_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:55:56.987789+00:00
-- url     : https://prove2.me/theorems/60d8da7b-76ca-51a1-84ce-84afaf99113a
-- title:
--   KL: sing H eq
-- statement:
--   The KL construction uses the sing H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/IsAcyclicSpace.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/IsAcyclicSpace.lean#L19-L20

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory unitInterval
open scoped Topology
open UpperTheory UpperTheory.V UpperTheory.V.KL

theorem UpperTheory.V.KL.singH_eq (X : TopCat.{0}) (n : ℕ) :
    singH X n = ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ZZ).obj X := by sorry
