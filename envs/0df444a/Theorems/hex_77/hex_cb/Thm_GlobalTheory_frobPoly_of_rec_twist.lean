-- Prove2me | Theorems.hex_77.hex_cb.Thm_GlobalTheory_frobPoly_of_rec_twist
-- name    : GlobalTheory.frobPoly_of_rec_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:08.89563+00:00
-- url     : https://prove2.me/theorems/77cbcbd5-ca6e-596a-a1e6-298371ac3a40
-- title:
--   Global Theory: frob Poly of rec twist
-- statement:
--   The Global Theory construction uses the frob Poly of rec twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobPolyOfRecTwist.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobPolyOfRecTwist.lean#L19-L46

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPolyOfRecTwist
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory

theorem GlobalTheory.frobPoly_of_rec_twist : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : Formalism.ConjugateSelfDual.IsPlaceOver A w) {l : ℕ} [Fact l.Prime] (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Formalism.ConjugateSelfDual.Qbar l ≃+* ℂ) {m : ℕ} {r : Formalism.ConjugateSelfDual.G E Ω →* GL (Fin m) (Formalism.ConjugateSelfDual.Qbar l)}, Continuous r → ∀ {rc : GlobalTheory.LocGL.IrrGL (w.adicCompletion E) → GlobalTheory.WeilDeligne.WD h}, GlobalTheory.LocLanglands.IsRec h rc → ∀ {σ : GlobalTheory.SmGL.IrrRep (GL (Fin m) (w.adicCompletion E))} {α : Fin m → ℂˣ}, GlobalTheory.SmGL.HasSatake σ.ρ α → GlobalTheory.WeilDeligne.wdOf h hl ι r = (rc (GlobalTheory.LocLanglands.cls σ)).lpTw ((1 - (m : ℝ)) / 2) → ∀ {g : Formalism.ConjugateSelfDual.G E Ω}, Formalism.ConjugateSelfDual.IsFrob (F := E) A (Formalism.ConjugateSelfDual.normV w) g → ((r g⁻¹ : GL (Fin m) (Formalism.ConjugateSelfDual.Qbar l)) : Matrix (Fin m) (Fin m) (Formalism.ConjugateSelfDual.Qbar l)).charpoly.map (ι : Formalism.ConjugateSelfDual.Qbar l →+* ℂ) = GlobalTheory.SphPar.frobPoly (Formalism.ConjugateSelfDual.normV w) m ((Finset.univ.val.map α).map fun b : ℂˣ => (b : ℂ)) := by sorry
