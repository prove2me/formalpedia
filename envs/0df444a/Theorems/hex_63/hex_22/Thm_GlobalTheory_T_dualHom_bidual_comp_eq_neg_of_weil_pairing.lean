-- Prove2me | Theorems.hex_63.hex_22.Thm_GlobalTheory_T_dualHom_bidual_comp_eq_neg_of_weil_pairing
-- name    : GlobalTheory.T.dualHom_bidual_comp_eq_neg_of_weil_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:43.075041+00:00
-- url     : https://prove2.me/theorems/632233e4-01fd-5cbe-888b-97a9095a5584
-- title:
--   T: dual Hom bidual comp eq neg of weil pairing
-- statement:
--   The T construction uses the dual Hom bidual comp eq neg of weil pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationUniqueAmongDualMapsStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationUniqueAmongDualMapsStatement.lean#L20-L21

import Mathlib
import Definitions.hex_c3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMaps
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMapsStatement
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_89.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrequencyIndexing_pairing
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualHom_bidual_comp_eq_neg_of_weil_pairing : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k} (tw : GG.TorsionTower t.G) (I : GeomTate Dw t), ∀ φ : GG ⟶ GG.dual, (∀ ψ ψ' : GG ⟶ GG.dual, (∀ (x y : Dw.La) (n : ℕ), muRoot (pairing GG k (tau tw I x) (tateMap GG GG.dual k ψ (tau tw I y))) n = muRoot (pairing GG k (tau tw I x) (tateMap GG GG.dual k ψ' (tau tw I y))) n) → ψ = ψ') → (∀ (x y : Dw.La) (n : ℕ), muRoot (pairing GG k (tau tw I x) (tateMap GG GG.dual k φ (tau tw I y))) n = ((I.ζ (p ^ n) ^ Dw.EF x y : kˣ) : k)) → GG.bidual.hom ≫ dualHom GG GG.dual φ = -φ := by sorry
