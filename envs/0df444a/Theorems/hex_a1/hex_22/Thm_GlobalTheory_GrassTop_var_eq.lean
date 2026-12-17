-- Prove2me | Theorems.hex_a1.hex_22.Thm_GlobalTheory_GrassTop_var_eq
-- name    : GlobalTheory.GrassTop.var_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:21.125477+00:00
-- url     : https://prove2.me/theorems/a12258f8-d617-5f11-81d9-75a4638b483f
-- title:
--   Grass Top: var eq
-- statement:
--   The Grass Top construction uses the var eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L65-L69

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

theorem GlobalTheory.GrassTop.var_eq {H : Host E} (x : (E →+* ℂ) × ℕ) : ∃ σ : GlobalTheory.AllWt.Psi H, ∃ y, x = renVar σ y := by sorry
