-- Prove2me | Theorems.hex_a7.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_ThetaUniq_pureA_algebraMap__274245a69c4f
-- name    : P2M_GlobalTheory_CompanionTheory_ThetaUniq_pureA_algebraMap__274245a69c4f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:52.214582+00:00
-- url     : https://prove2.me/theorems/a7e8de47-eef1-5bfc-9c41-59f5e396fa0c
-- title:
--   P2 M Global Theory Companion Theory Theta Uniq pure A algebra Map  274245a69c4f: P2 M Global Theory Companion Theory Theta Uniq pure A algebra Map  274245a69c4f
-- statement:
--   The P2 M Global Theory Companion Theory Theta Uniq pure A algebra Map  274245a69c4f construction uses the P2 M Global Theory Companion Theory Theta Uniq pure A algebra Map  274245a69c4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L244-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L244-L252

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq

theorem P2M_GlobalTheory_CompanionTheory_ThetaUniq_pureA_algebraMap__274245a69c4f (F : Type) [Field F] [NumberField F] {κ : Type} (f : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (ξ : κ → F) :
    pureA F f g (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) =
      f (fun i => mixedEmbedding F (ξ i)) * g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«ThetaUniq».«pureA_algebraMap'» := P2M_GlobalTheory_CompanionTheory_ThetaUniq_pureA_algebraMap__274245a69c4f
