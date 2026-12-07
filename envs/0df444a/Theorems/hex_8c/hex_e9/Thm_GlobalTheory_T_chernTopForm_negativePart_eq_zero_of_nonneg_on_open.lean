-- Prove2me | Theorems.hex_8c.hex_e9.Thm_GlobalTheory_T_chernTopForm_negativePart_eq_zero_of_nonneg_on_open
-- name    : GlobalTheory.T.chernTopForm_negativePart_eq_zero_of_nonneg_on_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:03:27.216416+00:00
-- url     : https://prove2.me/theorems/8ce91bf3-7cfa-5c65-8325-bb4508beec07
-- title:
--   T: chern Top Form negative Part eq zero of nonneg on open
-- statement:
--   The T construction uses the chern Top Form negative Part eq zero of nonneg on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernTopFormNegativePartEqZeroOfNonnegOnOpenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernTopFormNegativePartEqZeroOfNonnegOnOpenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopFormNegativePartEqZeroOfNonnegOnOpen
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopFormNegativePartEqZeroOfNonnegOnOpenStatement
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial MeasureTheory
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernTopForm_negativePart_eq_zero_of_nonneg_on_open : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {ι : Type} {m : ι → ℕ} (E : Fr (ratOf X) m 0) (O : X.X.Opens) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ) (R : MvPolynomial (ι × ℕ) ℝ), (∀ y ∈ ptsIn X.str σ O, ∀ c : AlgChart X.str σ X.dim, y ∈ c.e.source → ∀ A ∈ E.S (under y), 0 ≤ chernTop R (fun w => H A (c.e.symm w)) (c.e y)) → chernTopPart E H R (-1) (ptsIn X.str σ O) = 0 := by sorry
