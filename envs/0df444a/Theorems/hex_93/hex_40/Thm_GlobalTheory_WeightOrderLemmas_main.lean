-- Prove2me | Theorems.hex_93.hex_40.Thm_GlobalTheory_WeightOrderLemmas_main
-- name    : GlobalTheory.WeightOrderLemmas.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:15.807976+00:00
-- url     : https://prove2.me/theorems/93406ca7-ef5b-5f2c-86f1-29e3d4105020
-- title:
--   Weight Order Lemmas: main
-- statement:
--   The Weight Order Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L2044-L2046
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L2044-L2046

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder

theorem GlobalTheory.WeightOrderLemmas.main : ∀ (E : Type) [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (n : ℕ) (Ix : Type) [inst_3 : Fintype Ix] (pl : Ix → E →+* ℂ), GlobalTheory.FrameRead.IsEnum H pl → ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.p Dw + ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.q Dw ≤ n → ∀ (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (s : Ix → ℤ) (lam : Ix → Formalism.BasicNotions.DomWeight n), (∀ (τ : E →+* ℂ), Antitone fun (i : ℕ) ↦ a (τ, i)) → GlobalTheory.FrameRead.WtIs Dw pl a s lam → (∀ P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i), ∃ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F) ∧ (∀ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, ∃! P : MvPolynomial (Formalism.L2.Pj.Letter (E →+* ℂ) (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n) ↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c), (P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i)) ∧ DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F) ∧ ∀ (g : Ix → GL (Fin n) ↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)), ∀ P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i), ∀ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F → DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) (DFunLike.coe (GlobalTheory.FrameRead.letAct Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) g) P) = (∏ t : Ix, Matrix.det (Units.val (g t)) ^ (-s t)) • (GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * DFunLike.coe (Formalism.L2.DIV.actP lam g) F) := by sorry
