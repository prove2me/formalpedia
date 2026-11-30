-- Prove2me | Theorems.hex_71.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_AENeighbourhoods_exists_repr_of_int_c51e6e82ed72
-- name    : P2M_GroundTheory_Heights__Heights_StrongApprox_AENeighbourhoods_exists_repr_of_int_c51e6e82ed72
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:38:53.102339+00:00
-- url     : https://prove2.me/theorems/712a7b1c-fbdb-434b-871c-24bfa78f44eb
-- title:
--   P2 M Ground Theory Heights  Heights Strong Approx AENeighbourhoods exists repr of int c51e6e82ed72: P2 M Ground Theory Heights  Heights Strong Approx AENeighbourhoods exists repr of int c51e6e82ed72
-- statement:
--   The P2 M Ground Theory Heights  Heights Strong Approx AENeighbourhoods exists repr of int c51e6e82ed72 construction uses the P2 M Ground Theory Heights  Heights Strong Approx AENeighbourhoods exists repr of int c51e6e82ed72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/PAENeighbourhoods.lean#L92-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/PAENeighbourhoods.lean#L92-L119

import Mathlib
import Definitions.hex_40.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Statements
import Definitions.hex_01.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PAENeighbourhoods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.StrongApprox
open Matrix NumberField IsDedekindDomain TensorProduct Topology ReciprocityTheory.ChartRestriction.G.SA
open GroundTheory.Heights₂.Heights.StrongApprox.AENeighbourhoods
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem P2M_GroundTheory_Heights__Heights_StrongApprox_AENeighbourhoods_exists_repr_of_int_c51e6e82ed72
    (hsep : ∀ a b : AE F E, (∀ v, compAt E v a = compAt E v b) → a = b)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : AE F E} (h0 : ∀ v ∈ S, compAt E v m = 0)
    (hI : ∀ v ∉ S, compAt E v m ∈ intAt E v) :
    ∃ X : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → FiniteAdeleRing (𝓞 F) F,
      (∀ l, ∀ v ∈ S, X l v = 0) ∧ (∀ l, ∀ v ∉ S, X l v ∈ v.adicCompletionIntegers F) ∧
      m = ∑ l, X l ⊗ₜ[F] intBasis E l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StrongApprox».«AENeighbourhoods».«exists_repr_of_int» := P2M_GroundTheory_Heights__Heights_StrongApprox_AENeighbourhoods_exists_repr_of_int_c51e6e82ed72
