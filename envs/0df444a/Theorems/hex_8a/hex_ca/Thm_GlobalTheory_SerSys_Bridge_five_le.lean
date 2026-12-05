-- Prove2me | Theorems.hex_8a.hex_ca.Thm_GlobalTheory_SerSys_Bridge_five_le
-- name    : GlobalTheory.SerSys.Bridge.five_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:02:03.907328+00:00
-- url     : https://prove2.me/theorems/8acad111-2078-545b-942b-ccc0d048a226
-- title:
--   Bridge: five le
-- statement:
--   The Bridge construction uses the five le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasLabelOfIsCuspOf.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasLabelOfIsCuspOf.lean#L62-L69

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_35.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootsBarEq
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharInOfIsCharLab
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Bridge
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.TypeLeaf
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.Bridge.factT

theorem GlobalTheory.SerSys.Bridge.five_le (D : D7) (k : Fin 2) : 5 ≤ D.host.g k := by sorry
