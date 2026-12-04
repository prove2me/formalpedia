-- Prove2me | Theorems.hex_56.hex_ab.Thm_GlobalTheory_OneFormTest_csum_gaOp_good
-- name    : GlobalTheory.OneFormTest.csum_gaOp_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:47.592903+00:00
-- url     : https://prove2.me/theorems/56ab572f-8794-5080-8aa0-40fffaec12e1
-- title:
--   One Form Test: csum ga Op good
-- statement:
--   The One Form Test construction uses the csum ga Op good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L153-L166

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J} (X : CxData F.amb)
omit X

theorem GlobalTheory.OneFormTest.csum_gaOp_good (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (hB : B.Ok s)
    {Y : Finset (G → K)} (hY : ∀ χ ∈ Y, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (x y : B.S.Forms) :
    B.S.csum (B.S.gaOp B.r (goodAt Y P ψ) x : B.S.Cl → B.S.V) (y : B.S.Cl → B.S.V) =
      B.S.csum (x : B.S.Cl → B.S.V) (B.S.gaOp B.r (goodAt Y P ψ) y : B.S.Cl → B.S.V) := by sorry
