-- Prove2me | Theorems.hex_87.hex_90.Thm_P2M_GlobalTheory_Published_CharWDTest_holds_abs__4f1775a16987
-- name    : P2M_GlobalTheory_Published_CharWDTest_holds_abs__4f1775a16987
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:57.392077+00:00
-- url     : https://prove2.me/theorems/87909934-78ca-52bc-90c4-9274a3267c03
-- title:
--   P2 M Global Theory Published Char WDTest holds abs  4f1775a16987: P2 M Global Theory Published Char WDTest holds abs  4f1775a16987
-- statement:
--   The P2 M Global Theory Published Char WDTest holds abs  4f1775a16987 construction uses the P2 M Global Theory Published Char WDTest holds abs  4f1775a16987 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/ExistsPrimeNotMem.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/ExistsPrimeNotMem.lean#L86-L100

import Mathlib
import Definitions.hex_f4.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoldsFinite_b44be22535f24c65
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_27.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ExistsPrimeNotMem_160cf5b2e4b13dbf
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne Polynomial TensorProduct Module
open GlobalTheory.Published.ParamAboveModel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharWDTest
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (ι : Om l ≃+* ℂ)
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : GlobalTheory.Pst.Induces Bw)

theorem P2M_GlobalTheory_Published_CharWDTest_holds_abs__4f1775a16987 (hB : DeRhamPotSemistable) (hT : Nonempty (LocTied l P AI))
    {art : Ideles E →* Gab E Ω} (hart : IsGlobalArtin art)
    {μ : G E Ω →* (Qbar l)ˣ} (hμ : Continuous μ)
    (hL : IsLAdicOf art ι (Model.absPow E (1 : ℕ)) (fun _ => ((1 : ℕ) : ℤ)) μ)
    {ξ : (w.adicCompletion E)ˣ →* ℂˣ} (hξ : GlobalTheory.NPin.IsComp (Model.absPow E (1 : ℕ)) w ξ)
    {a : Weil h →* (w.adicCompletion E)ˣ} (ha : IsLocalArtin h a) :
    wdAt P ι Bw h hj ((rk1 μ).comp (Dec (F := E) A).subtype) = WD.lpOfChar h (ξ.comp a) (ha.smooth hξ.1) := by sorry

alias «GlobalTheory».«Published».«CharWDTest».«holds_abs'» := P2M_GlobalTheory_Published_CharWDTest_holds_abs__4f1775a16987
