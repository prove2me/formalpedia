-- Prove2me | Theorems.hex_6c.hex_8a.Thm_GlobalTheory_T_adm_apply_mul_ren_eq_zero_of_mem_J
-- name    : GlobalTheory.T.adm_apply_mul_ren_eq_zero_of_mem_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:18:22.865209+00:00
-- url     : https://prove2.me/theorems/6c8a2416-874f-5a4c-aada-16cad757b686
-- title:
--   T: adm apply mul ren eq zero of mem J
-- statement:
--   The T construction uses the adm apply mul ren eq zero of mem J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormKillsGrassmannianRelationCopiStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleChernFormKillsGrassmannianRelationCopiStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopi
import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adm_apply_mul_ren_eq_zero_of_mem_J : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ), GlobalTheory.Schubert.admitted H Dw Θ → ∀ (τ : GlobalTheory.AllWt.Psi H) (j : MvPolynomial (Bool × ℕ) ℝ), j ∈ GlobalTheory.GrassTop.J Dw.p Dw.q → ∀ r : MvPolynomial ((E →+* ℂ) × ℕ) ℝ, Θ (r * GlobalTheory.GrassTop.ren τ j) = 0 := by sorry
