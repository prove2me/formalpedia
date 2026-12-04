-- Prove2me | Theorems.hex_a1.hex_b7.Thm_GlobalTheory_JetPoint_blockAct_substAdj
-- name    : GlobalTheory.JetPoint.blockAct_substAdj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:47.50106+00:00
-- url     : https://prove2.me/theorems/a1b7f6d9-da21-5d8a-bfbf-8b130be2d682
-- title:
--   Jet Point: block Act subst Adj
-- statement:
--   The Jet Point construction uses the block Act subst Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L197-L206

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {ι : Type} [Fintype ι] {a b : ℕ}
omit [Fintype ι]

theorem GlobalTheory.JetPoint.blockAct_substAdj (hab : a ≤ b) (ap : ι → Matrix (Fin a) (Fin b) L) (g : ι → Matrix (Fin b) (Fin b) L)
    (P : Pol L ι a) : blockAct L g (substAdj hab ap P) = substAdj hab (fun τ => ap τ * g τ) P := by sorry
