-- Prove2me | Theorems.hex_56.hex_5d.Thm_GlobalTheory_Published_CharAboveModel_hypotheses_met
-- name    : GlobalTheory.Published.CharAboveModel.hypotheses_met
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:32:37.142738+00:00
-- url     : https://prove2.me/theorems/565dfae8-9f70-5310-b205-7fa5dd056bb9
-- title:
--   Char Above Model: hypotheses met
-- statement:
--   The Char Above Model construction uses the hypotheses met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ConclusionAbsPow.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ConclusionAbsPow.lean#L151-L162

import Mathlib
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharAboveModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Published.CharAboveModel.hypotheses_met [IsAlgClosure E Ω] (ι : Qbar l ≃+* ℂ) (art : Ideles E →* Gab E Ω) (ha : IsGlobalArtin art)
    (m : ℕ) (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l) :
    ∃ μ : G E Ω →* (Qbar l)ˣ, IsAlgPos (absPow E m) (fun _ => (m : ℤ)) ∧ Continuous μ ∧
      IsLAdicOf art ι (absPow E m) (fun _ => (m : ℤ)) μ ∧ ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∃ (LL : FinExt l) (Bw : LocBridge l E Ω (Dec (F := E) A) ↥(OL LL)), GlobalTheory.Pst.Induces Bw ∧
        ∃ (τ : E →+* Qbar l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥Bw.Kw.1), IsInduced Bw τ τ' := by sorry
