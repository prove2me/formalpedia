-- Prove2me | Theorems.hex_69.hex_3d.Thm_UpperTheory_V_Loc_PstExact_charPol_equiv
-- name    : UpperTheory.V.Loc.PstExact.charPol_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:28.338019+00:00
-- url     : https://prove2.me/theorems/693d3c6c-cb8a-5d3a-a805-02f40a593454
-- title:
--   Pst Exact: char Pol equiv
-- statement:
--   The Pst Exact construction uses the char Pol equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L239-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L239-L245

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
include T

theorem UpperTheory.V.Loc.PstExact.charPol_equiv {n : ℕ} {ρ₁ ρ₂ : Representation ↥LL.1 ↥(GK Bw.Kw) (Fin n → ↥LL.1)}
    (e : (Fin n → ↥LL.1) ≃ₗ[↥LL.1] (Fin n → ↥LL.1)) (he : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x)) (hV : IsPst P ρ₁) :
    IsPst P ρ₂ ∧ ∀ σ, (wdPst P ι Bw h hj ρ₁).charPol σ = (wdPst P ι Bw h hj ρ₂).charPol σ := by sorry
