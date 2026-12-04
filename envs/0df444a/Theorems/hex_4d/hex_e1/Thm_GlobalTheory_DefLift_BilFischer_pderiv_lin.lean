-- Prove2me | Theorems.hex_4d.hex_e1.Thm_GlobalTheory_DefLift_BilFischer_pderiv_lin
-- name    : GlobalTheory.DefLift.BilFischer.pderiv_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:39:20.970673+00:00
-- url     : https://prove2.me/theorems/4de1a1c9-b8aa-5d0a-b1ba-d3f77cac2095
-- title:
--   Bil Fischer: pderiv lin
-- statement:
--   The Bil Fischer construction uses the pderiv lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBilinearFischerPairingMatrixEntryPolynomia.lean#L73-L88

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Theorems.hex_ef.hex_56.Thm_Formalism_E_FockPermanent_pderiv_lin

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

theorem GlobalTheory.DefLift.BilFischer.pderiv_lin (A : σ → σ → ℂ) (v : σ) (Q : MvPolynomial σ ℂ) :
    pderiv v (lin A Q) = ∑ w, A w v • lin A (pderiv w Q) := by sorry
