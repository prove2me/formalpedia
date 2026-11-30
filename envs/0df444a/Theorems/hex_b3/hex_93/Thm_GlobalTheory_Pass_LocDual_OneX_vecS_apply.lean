-- Prove2me | Theorems.hex_b3.hex_93.Thm_GlobalTheory_Pass_LocDual_OneX_vecS_apply
-- name    : GlobalTheory.Pass.LocDual.OneX.vecS_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:15:33.735776+00:00
-- url     : https://prove2.me/theorems/b3937576-4067-55f6-8951-7b047563a9c5
-- title:
--   One X: vec S apply
-- statement:
--   The One X construction uses the vec S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankSpanVecSLe.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankSpanVecSLe.lean#L22-L22

import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestricStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanVecSLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) (a n : ℕ)
variable {φ a n}

theorem GlobalTheory.Pass.LocDual.OneX.vecS_apply (v : Fin a → Fin n → K) (b : Fin a) (j : Fin n) : vecS φ a n v b j = φ (v b j) := by sorry
