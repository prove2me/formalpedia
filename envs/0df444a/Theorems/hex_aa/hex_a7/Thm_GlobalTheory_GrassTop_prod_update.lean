-- Prove2me | Theorems.hex_aa.hex_a7.Thm_GlobalTheory_GrassTop_prod_update
-- name    : GlobalTheory.GrassTop.prod_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:25:57.692016+00:00
-- url     : https://prove2.me/theorems/aaa71ed2-2cc2-5c59-b078-2934a5d963dd
-- title:
--   Grass Top: prod update
-- statement:
--   The Grass Top construction uses the prod update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L26-L32

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpanStatement
import Definitions.hex_4b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopiesStatement
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopiStatement
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.GrassTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.GrassTop.prod_update {H : Host E} (g : GlobalTheory.AllWt.Psi H → MvPolynomial (Bool × ℕ) ℝ) (σ : GlobalTheory.AllWt.Psi H)
    (h : MvPolynomial (Bool × ℕ) ℝ) :
    ∏ τ, ren τ (Function.update g σ h τ) = ren σ h * ∏ τ ∈ Finset.univ.erase σ, ren τ (g τ) := by sorry
