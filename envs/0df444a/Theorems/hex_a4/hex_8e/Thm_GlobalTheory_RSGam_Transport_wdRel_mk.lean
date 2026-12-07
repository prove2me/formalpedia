-- Prove2me | Theorems.hex_a4.hex_8e.Thm_GlobalTheory_RSGam_Transport_wdRel_mk
-- name    : GlobalTheory.RSGam.Transport.wdRel_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:55.79598+00:00
-- url     : https://prove2.me/theorems/a48e7e15-d8ac-58e4-83c6-623302ed1a2e
-- title:
--   Transport: wd Rel mk
-- statement:
--   The Transport construction uses the wd Rel mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GamGalEqOfPlaceIso.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GamGalEqOfPlaceIso.lean#L31-L40

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_ce.hex_91.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SupercuspidalLanglands_c1a1247cd418d9fa
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasGammaX
import Definitions.hex_87.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuation
import Definitions.hex_e7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportIrrGLBijectiveDegreeCharZero
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIso
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymm
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsTransport
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_67.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GamGalEqOfPlaceIso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep GlobalTheory.FunExt GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RSGam GlobalTheory.RSGam.Transport
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {E' Ω' : Type} [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω']
  {A' : ValuationSubring Ω'} {w' : HeightOneSpectrum (𝓞 E')} {h' : IsPlaceOver A' w'}
  {φ : Ω ≃+* Ω'}

theorem GlobalTheory.RSGam.Transport.wdRel_mk (c : Weil h ≃* Weil h') (hcr : ∀ σ σ', WeilRel φ σ σ' ↔ c σ = σ')
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : WDRep h V) (b' : WDRep h' V)
    (hN : b.N = b'.N) (hρ : ∀ σ, b'.ρ (c σ) = b.ρ σ) : WDRel φ (WD.mk b) (WD.mk b') := by sorry
