-- Prove2me | Theorems.hex_c9.hex_dc.Thm_GlobalTheory_CoverDatum_exists_move
-- name    : GlobalTheory.CoverDatum.exists_move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:30:00.03006+00:00
-- url     : https://prove2.me/theorems/c9dcdab0-b7e9-5ea7-8d6c-255d318fec8a
-- title:
--   Cover Datum: exists move
-- statement:
--   The Cover Datum construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsometryInGam.lean#L220-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsometryInGam.lean#L220-L260

import Mathlib
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
open GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter GlobalTheory.PinnedClassSum Formalism.L2.Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoverDatum.exists_move (S V : HSp D) (βS : GL (Fin S.rank) (EAf D)) (β : GL (Fin V.rank) (EAf D))
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hβ : IsSDFrame V β Λ 1) (e : AE D)
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
    (d : DeltaDat Xo c n) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (hι : GlobalTheory.Member.IotaOK Dw V io) (hpq : 1 ≤ Dw.p + Dw.q) (hd : d.IsLev) (hA₂ : d.l₂.A = 1)
    (hint : ∀ x : Fin S.rank → Dw.La, IsIntM (uMat S V βS β e fun b => io (x b)))
    (xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ) {χ : (AE D)ˣ →* Circle} {ξ : HChar D.host.E} (hχ : ChrEq χ ξ)
    (hxi : ∀ (g : GA D V) (x : (AE D)ˣ), IsDetRoot V g x →
      ((xi (Matrix.GeneralLinearGroup.det (finHom V g)) : ℂˣ) : ℂ) = ((χ x : Circle) : ℂ))
    (ht : ∀ P, ξ.TameAt P) (Q : Finset (Pl D.host.E)) (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ)
    (hres : ∀ P ∈ Q, IsRes ξ P (ch P)) (hQ : ∀ P ∈ Q, d.I ≤ P.asIdeal)
    (hram : ∀ P, ¬ ξ.UnrAt P → P ∈ Q ∨ ∃ P' ∈ Q, Lev.IsConjPl P' P)
    (ψ : (LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) →* c.Fˣ)
    (hψ : ∀ (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) (s : Sim Dw), s.InGam l d.l₂ →
      (∀ a, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = k (Submodule.Quotient.mk a)) →
      ∀ u : GA D V, L2.Pj.gLat V u = latHat V → (∀ a, ∃ w ∈ latGHat V 1,
        (finHom V u).1.mulVec (finVec V (io a)) = finVec V (io (s.f d.l₂.M a)) + d.l₂.M • w) →
      (((ψ k : c.Fˣ) : c.F) : ℂ) = (xi (Matrix.GeneralLinearGroup.det (finHom V u)) : ℂˣ))
    (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) :
    ∃ (f : Dw.La →ₗ[𝓞 D.host.E] Dw.La) (y : ∀ P : Pl D.host.E, GL (Fin V.rank) (kP P)),
      (∀ x, (Submodule.Quotient.mk (f x) : LaI Xo c d) = k (Submodule.Quotient.mk x)) ∧
      (∀ x x', (d.pd : ℤ) ∣ Dw.EF (f x) (f x') - Dw.EF x x') ∧
      (∀ P ∈ Q, ∀ x : Fin S.rank → Dw.La, redM P (uMat S V βS β e fun b => io (x b)) =
        redM P (uMat S V βS β e fun b => io (f (x b))) * (y P).val) ∧
      (((ψ k : c.Fˣ) : c.F) : ℂ) = ∏ P ∈ Q, ((ch P (Matrix.GeneralLinearGroup.det (y P)) : ℂˣ) : ℂ) := by sorry
