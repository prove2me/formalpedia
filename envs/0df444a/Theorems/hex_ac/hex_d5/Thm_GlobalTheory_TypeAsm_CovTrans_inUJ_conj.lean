-- Prove2me | Theorems.hex_ac.hex_d5.Thm_GlobalTheory_TypeAsm_CovTrans_inUJ_conj
-- name    : GlobalTheory.TypeAsm.CovTrans.inUJ_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:44.938103+00:00
-- url     : https://prove2.me/theorems/acd58a08-b34c-56e7-a01c-2eeff674d9e8
-- title:
--   Cov Trans: in UJ conj
-- statement:
--   The Cov Trans construction uses the in UJ conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L23-L32

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {n m : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeAsm.CovTrans.inUJ_conj (Q : Matrix (Fin n) (Fin m) ℂ) (Qi : Matrix (Fin m) (Fin n) ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (hQ : Q * Qi = 1) (hH : Qᴴ * Formalism.REAL.Jm ε * Q = H) (x : Matrix (Fin m) (Fin m) ℂ) (hx : xᴴ * H * x = H) :
    Formalism.REAL.inUJ ε (Q * x * Qi) := by sorry
