-- Prove2me | Theorems.hex_65.hex_5f.Thm_GlobalTheory_CompanionTheory_NodeSep_tens_law
-- name    : GlobalTheory.CompanionTheory.NodeSep.tens_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:27:11.42358+00:00
-- url     : https://prove2.me/theorems/655fd73b-2657-5bc5-9b3a-0db26ec75bef
-- title:
--   Node Sep: tens law
-- statement:
--   The Node Sep construction uses the tens law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L361-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L361-L394

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ} {t₁ : Tr E r} {t₂ : Tr E s} {w : Pl E}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.CompanionTheory.NodeSep.tens_law (h₁ : ∀ g, ∀ x ∈ t₁.space, ((finRep E r).comp (locGL E r w)) g x ∈ t₁.space)
    (h₂ : ∀ g, ∀ x ∈ t₂.space, ((finRep E s).comp (locGL E s w)) g x ∈ t₂.space)
    (ℓ₁ : Sm E r →ₗ[ℂ] X) (ℓ₂ : Sm E s →ₗ[ℂ] Y) (τ₁ : Representation ℂ (GLw r w) X) (τ₂ : Representation ℂ (GLw s w) Y)
    (e₁ : ∀ g, ∀ x ∈ t₁.space, SmVec ((finRep E r).comp (locGL E r w)) x → ℓ₁ (((finRep E r).comp (locGL E r w)) g x) = τ₁ g (ℓ₁ x))
    (e₂ : ∀ g, ∀ x ∈ t₂.space, SmVec ((finRep E s).comp (locGL E s w)) x → ℓ₂ (((finRep E s).comp (locGL E s w)) g x) = τ₂ g (ℓ₂ x))
    {φ : Sm E (r + s)} (hφ : φ ∈ (Tr.node t₁ t₂).space) (hs : SmVec ((finRep E (r + s)).comp (locGL E (r + s) w)) φ)
    (k : Kinf E (r + s)) {y : GL (Fin (r + s)) (Af E)} (hy : GeneralLinearGroup.map (pLoc E w) y = 1)
    (p : GlobalTheory.SmGL.parab (w.adicCompletion E) (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s)))) (g : GLw (r + s) w) :
    TensorProduct.map (ℓ₁ ∘ₗ t₁.space.subtype) (ℓ₂ ∘ₗ t₂.space.subtype)
        (prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w (p.1 * g)) φ)) =
      ((GlobalTheory.SmGL.twist ((GlobalTheory.SmGL.extTensor τ₁ τ₂).comp
          (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin r) (Fin s)).symm.toMonoidHom)
          (GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin r) (Fin s)))).comp
          (GlobalTheory.SmGL.leviProj (w.adicCompletion E) (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum (rfl : r + s = r + s))))) p
        (TensorProduct.map (ℓ₁ ∘ₗ t₁.space.subtype) (ℓ₂ ∘ₗ t₂.space.subtype)
          (prodInv t₁.space t₂.space (sl k (y * locGL E (r + s) w g) φ))) := by sorry
