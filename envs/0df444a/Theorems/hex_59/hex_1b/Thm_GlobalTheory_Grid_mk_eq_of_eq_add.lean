-- Prove2me | Theorems.hex_59.hex_1b.Thm_GlobalTheory_Grid_mk_eq_of_eq_add
-- name    : GlobalTheory.Grid.mk_eq_of_eq_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:26:34.820101+00:00
-- url     : https://prove2.me/theorems/591b1691-53f7-5999-8e60-786068ac54cc
-- title:
--   Grid: mk eq of eq add
-- statement:
--   The Grid construction uses the mk eq of eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsFiniteDatumOfHomLatticeCosetSelfDual.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsFiniteDatumOfHomLatticeCosetSelfDual.lean#L24-L35

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFinVecOfDual
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFiniteDatumOfHomLatticeCosetSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open NumberField
open GlobalTheory.Grid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
variable {D : D7}

theorem GlobalTheory.Grid.mk_eq_of_eq_add {A : Type} [CommRing A] {R : Subring A} (J : Ideal R) {x y w : A} (hx : x ∈ R) (hy : y ∈ R)
    (hw : w ∈ R) {n : ℕ} (hn : (n : R) ∈ J) (h : x = y + n * w) :
    Ideal.Quotient.mk J ⟨x, hx⟩ = Ideal.Quotient.mk J ⟨y, hy⟩ := by sorry
