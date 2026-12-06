-- Prove2me | Theorems.hex_cc.hex_c6.Thm_GlobalTheory_HeisDerivSpan_fderiv_basis
-- name    : GlobalTheory.HeisDerivSpan.fderiv_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:18.65559+00:00
-- url     : https://prove2.me/theorems/ccc6ec04-1fe9-5cf8-90f8-167715581a76
-- title:
--   Heis Deriv Span: fderiv basis
-- statement:
--   The Heis Deriv Span construction uses the fderiv basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeFiniteSpan.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeFiniteSpan.lean#L28-L33

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergLineDerivativeFormula
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeFiniteSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ArchUniq
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.HeisDerivSpan
open GlobalTheory.HeisDeriv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDerivSpan.fderiv_basis {κ : Type} [Fintype κ] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℝ (κ → mixedEmbedding.mixedSpace F)) (f : SInf F κ)
    (z v : κ → mixedEmbedding.mixedSpace F) :
    fderiv ℝ (⇑f) z v = ∑ j, (b.repr v j : ℂ) * fderiv ℝ (⇑f) z (b j) := by sorry
