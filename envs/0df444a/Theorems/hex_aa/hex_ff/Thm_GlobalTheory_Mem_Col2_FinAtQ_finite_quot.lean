-- Prove2me | Theorems.hex_aa.hex_ff.Thm_GlobalTheory_Mem_Col2_FinAtQ_finite_quot
-- name    : GlobalTheory.Mem.Col2.FinAtQ.finite_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:43:46.262875+00:00
-- url     : https://prove2.me/theorems/aaff04bc-f874-5ad6-a832-8214b25bfaa4
-- title:
--   Fin At Q: finite quot
-- statement:
--   The Fin At Q construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupFiniteIndexAtFurtherPlace.lean#L100-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupFiniteIndexAtFurtherPlace.lean#L100-L168

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupLeBaseLatticeLevelStatement
import Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupContainsPrincipalCongruenceStatement
import Definitions.hex_9a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelProductIndex_ZeroMemLatSet
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_01.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlace
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_ThetaInter_finite_quot
import Theorems.hex_97.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_finite_quot_bc450d17568e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FinAtQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Mem.Col2.FinAtQ.finite_quot (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E))
    (hΛ : Module.Finite (𝓞 E) Λ) (g : ℕ) (hg : g ≠ 0) :
    Finite (latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) Λ ⧸
      mulSub (latS (F := F) (v.adicCompletion F)
      (tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) Λ) g) := by sorry
