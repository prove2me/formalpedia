-- Prove2me | Theorems.hex_c6.hex_0c.Thm_GlobalTheory_CompanionTheory_SuppFinTw_cover_of_fin
-- name    : GlobalTheory.CompanionTheory.SuppFinTw.cover_of_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:40:38.111195+00:00
-- url     : https://prove2.me/theorems/c60c3917-cfba-5e76-ac9b-461f2c1293b4
-- title:
--   Supp Fin Tw: cover of fin
-- statement:
--   The Supp Fin Tw construction uses the cover of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfTwist.lean#L70-L87

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
open scoped Pointwise

theorem GlobalTheory.CompanionTheory.SuppFinTw.cover_of_fin {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (θ : H →* H) (K : Subgroup H)
    (hK : IsCompact (K : Set H)) (d : H) (C : Set H)
    (hf : {q : DoubleCoset.Quotient (twCent θ d : Set H) (K : Set H) | ∃ k ∈ K,
      (Quotient.out q * k)⁻¹ * d * θ (Quotient.out q * k) ∈ C}.Finite) :
    ∃ B : Set H, IsCompact B ∧ ∀ z, z⁻¹ * d * θ z ∈ C → ∃ t ∈ twCent θ d, t⁻¹ * z ∈ B := by sorry
