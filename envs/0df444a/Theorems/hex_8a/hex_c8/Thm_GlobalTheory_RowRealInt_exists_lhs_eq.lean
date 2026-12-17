-- Prove2me | Theorems.hex_8a.hex_c8.Thm_GlobalTheory_RowRealInt_exists_lhs_eq
-- name    : GlobalTheory.RowRealInt.exists_lhs_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:10:10.547609+00:00
-- url     : https://prove2.me/theorems/8ac8270d-43ec-5d1f-88ff-7cbeff1155dc
-- title:
--   Row Real Int: exists lhs eq
-- statement:
--   The Row Real Int construction uses the exists lhs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowRealIteratedIntegralEqConstMulFinite.lean#L162-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowRealIteratedIntegralEqConstMulFinite.lean#L162-L212

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowRealIteratedIntegralEqConstMulFinite
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_e4.hex_2c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_supp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowRealInt
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.RowRealInt.exists_lhs_eq (hV : CellVan) (ch : Choice R) (hG : GrpAt ch) (hI : IterAt ch) (hInv : InvAt ch) (s : ℤˣ)
    (hSu : SuppOn ch s) (hRep : RepAt ch s) (hOK : ∀ t a, ch.S.SumOK t (ch.Phi a)) (z : T → ℂˣ)
    (P : PolRow ch.G × PolDown ch.G)
    (g : ∀ t : T, Fin ch.n → CosFam ch.G t → Vol ch.G → (PureDat ch.G t →₀ ℂ) → (R.HX t).H → ℂ)
    (hval : ∀ (ρ : ∀ j, Measure ((rowGrp ch.G j).subgroupOf (GfC _))) (μ : ∀ j, Measure (GfC (ch.G.V (.grid D.R.m j)))),
      (∀ j ∈ idx D, (ρ j).IsHaarMeasure ∧ (μ j).IsHaarMeasure) → ∀ (p : Pts ch.G), IsRealPt p →
      ∃ e : ℂ, ∀ t a τ, IsFlipFin t ch.S.B ch.rm (ch.Phi a) τ → ∀ (M : Vol ch.G) (hM : M.Is t),
        ∀ β ∈ ch.S.supp t (ch.Phi a), ∀ b, IsRep t ch.S.B s β b → ∀ M' τ', IsTermVol t ch.S.toGridChoice (ch.Phi a) β M' →
          ch.S.IsExpansion t (ch.Phi a) β τ' → ∀ y,
          wt ρ μ b * tot ch.W hM P τ (colFn ch a) (formTop ch t y) (p * b) =
            e * ((z t : ℂ)⁻¹ * g t a β M' τ' y)) :
    ∃ c : ℂ, ∀ t a τ, IsFlipFin t ch.S.B ch.rm (ch.Phi a) τ → ∀ M : Vol ch.G, M.Is t →
      ∀ (Mβ : CosFam ch.G t → Vol ch.G) (τβ : CosFam ch.G t → PureDat ch.G t →₀ ℂ),
        (∀ β ∈ ch.S.supp t (ch.Phi a), IsTermVol t ch.S.toGridChoice (ch.Phi a) β (Mβ β) ∧ ch.S.IsExpansion t (ch.Phi a) β (τβ β)) →
        ∀ y, lhs ch t M (Finsupp.single P 1) τ a y =
          c * ((z t : ℂ)⁻¹ * ∑ β ∈ (hOK t a).fin.toFinset, g t a β (Mβ β) (τβ β) y) := by sorry
