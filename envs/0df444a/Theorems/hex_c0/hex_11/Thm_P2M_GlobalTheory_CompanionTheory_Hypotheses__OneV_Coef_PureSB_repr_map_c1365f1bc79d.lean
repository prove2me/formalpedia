-- Prove2me | Theorems.hex_c0.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_repr_map_c1365f1bc79d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_repr_map_c1365f1bc79d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:00:24.130168+00:00
-- url     : https://prove2.me/theorems/c011f787-579b-5bb4-8cb0-02aa695b5f7a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB repr map c1365f1bc79d: P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB repr map c1365f1bc79d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB repr map c1365f1bc79d construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB repr map c1365f1bc79d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L26-L34

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_17.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PureCIsSchwartzBruhat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.PureSB
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_repr_map_c1365f1bc79d {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {d : ℕ}
    (b : Module.Basis (Fin d) F E) (f : R →ₐ[F] R') (z : R ⊗[F] E) (k : Fin d) :
    (Algebra.TensorProduct.basis R' b).repr (Algebra.TensorProduct.map f (AlgHom.id F E) z) k =
      f ((Algebra.TensorProduct.basis R b).repr z k) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«PureSB».«repr_map» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_repr_map_c1365f1bc79d
