-- Prove2me | Theorems.hex_71.hex_e8.Thm_UpperTheory_V_FieldIso_hasSatGL_of_equiv
-- name    : UpperTheory.V.FieldIso.hasSatGL_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:22:39.682067+00:00
-- url     : https://prove2.me/theorems/71e82db3-f188-5c72-9582-d50b0f0ec53c
-- title:
--   Field Iso: has Sat GL of equiv
-- statement:
--   The Field Iso construction uses the has Sat GL of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L455-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean#L455-L491

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
open GlobalTheory.LFun GlobalTheory.LFun.ConjPlace Formalism.UG GlobalTheory.PRep
omit [IsTotallyComplex E] [IsTotallyComplex F]

theorem UpperTheory.V.FieldIso.hasSatGL_of_equiv {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
    (c : v.adicCompletion F ≃+* w.adicCompletion E) (hc : ∀ x, Valued.v (c x) = Valued.v x)
    (hq : qV E w = qV F v) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin a) (v.adicCompletion F)) V} {ρ' : Representation ℂ (GL (Fin a) (w.adicCompletion E)) W}
    (T : V ≃ₗ[ℂ] W) (hT : ∀ g x, ρ' (Units.mapEquiv c.mapMatrix.toMulEquiv g) (T x) = T (ρ g x)) {B : Multiset ℂˣ}
    (h : HasSatGL v ρ B) : HasSatGL w ρ' B := by sorry
