-- Prove2me | Theorems.hex_a0.hex_99.Thm_GlobalTheory_Mem_Col2_ClsZero_cl_rep
-- name    : GlobalTheory.Mem.Col2.ClsZero.cl_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:06.499408+00:00
-- url     : https://prove2.me/theorems/a0990064-bfc9-5bdc-aa84-020b99680000
-- title:
--   Cls Zero: cl rep
-- statement:
--   The Cls Zero construction uses the cl rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L137-L138

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ClsZero
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}

theorem GlobalTheory.Mem.Col2.ClsZero.cl_rep {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} (S : GStep E K n) (c : S.Cl) : S.cl c.1 (S.rep c) = c := by sorry
