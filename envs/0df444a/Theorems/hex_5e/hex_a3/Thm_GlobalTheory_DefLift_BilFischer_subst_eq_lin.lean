-- Prove2me | Theorems.hex_5e.hex_a3.Thm_GlobalTheory_DefLift_BilFischer_subst_eq_lin
-- name    : GlobalTheory.DefLift.BilFischer.subst_eq_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:29.831107+00:00
-- url     : https://prove2.me/theorems/5ea37550-6477-5f0f-80b0-804e52d7642c
-- title:
--   Bil Fischer: subst eq lin
-- statement:
--   The Bil Fischer construction uses the subst eq lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L133-L143

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.BilFischer
variable {σ : Type} [Fintype σ]
open Classical

theorem GlobalTheory.DefLift.BilFischer.subst_eq_lin {ι : Type} [Fintype ι] {m n : ℕ} (a : ι → Matrix (Fin n) (Fin n) ℂ)
    (b : ι → Matrix (Fin m) (Fin m) ℂ) :
    subst a b = lin fun v w => if v.1 = w.1 then b v.1 w.2.1 v.2.1 * a v.1 v.2.2 w.2.2 else 0 := by sorry
