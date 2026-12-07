-- Prove2me | Theorems.hex_a4.hex_e4.Thm_GlobalTheory_PencilDisc_exists_specialise_ne_zero
-- name    : GlobalTheory.PencilDisc.exists_specialise_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:01:19.661709+00:00
-- url     : https://prove2.me/theorems/a4e4c2b0-39f1-5249-83e8-e106c6c1c70f
-- title:
--   Pencil Disc: exists specialise ne zero
-- statement:
--   The Pencil Disc construction uses the exists specialise ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantDerivativeNeZero.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantDerivativeNeZero.lean#L34-L51

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilLinePolynomialNatDegreeLeAndCoeffStatement
import Definitions.hex_f2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLeStatement
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreduciblePencilLinePolynomialGenericLineStatement
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantDerivativeNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.PencilDisc

theorem GlobalTheory.PencilDisc.exists_specialise_ne_zero : ∀ (F S T : Type) [Field F] [Infinite F] (R : MvPolynomial (S ⊕ T) F), R ≠ 0 → ∃ v : T → F, MvPolynomial.aeval (Sum.elim (fun i => (MvPolynomial.X i : MvPolynomial S F)) fun k => MvPolynomial.C (v k)) R ≠ 0 := by sorry
