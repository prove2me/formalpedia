-- Prove2me | Theorems.hex_b5.hex_2a.Thm_UpperTheory_GalN_V_isWDOf_of_hasSat
-- name    : UpperTheory.GalN.V.isWDOf_of_hasSat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:25:59.658384+00:00
-- url     : https://prove2.me/theorems/b52a8eb6-1b4a-5d6d-a9ea-3d97b23404a1
-- title:
--   V: is WDOf of has Sat
-- statement:
--   The V construction uses the is WDOf of has Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SphericalOfHasSat.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SphericalOfHasSat.lean#L56-L60

import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepOfPolarizedPairOfHyps
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_1e.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_UnrRecOfHasSat
import Definitions.hex_f6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteral
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5a.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SphericalOfHasSat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ} {π : CuspSub E a} {χ : HChar (maximalRealSubfield E)} {ι : Qbar l ≃+* ℂ}
  {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ} {HT : (E →+* Qbar l) → Multiset ℤ}

theorem UpperTheory.GalN.V.isWDOf_of_hasSat (H : IsGalU π χ ι r wt HT) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    {rc : IrrGL (w.adicCompletion E) → WD h} (hrc : IsRec h rc) {σ : SmIrr (GL (Fin a) (w.adicCompletion E))}
    (hσ : π.IsLocComp w σ) {S : Multiset ℂˣ} (hS : GlobalTheory.LFun.HasSatGL w σ.ρ S) : IsWDOf ι r (rc (algNorm σ)) := by sorry
