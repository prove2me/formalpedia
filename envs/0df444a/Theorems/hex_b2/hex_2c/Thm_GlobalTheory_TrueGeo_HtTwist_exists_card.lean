-- Prove2me | Theorems.hex_b2.hex_2c.Thm_GlobalTheory_TrueGeo_HtTwist_exists_card
-- name    : GlobalTheory.TrueGeo.HtTwist.exists_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:46:27.673491+00:00
-- url     : https://prove2.me/theorems/b22c54b1-5c58-54ab-9692-b4a7b3f073c5
-- title:
--   Ht Twist: exists card
-- statement:
--   The Ht Twist construction uses the exists card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumSubConst.lean#L12-L47

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtTwist

theorem GlobalTheory.TrueGeo.HtTwist.exists_card {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} (s : X ⟶ Sp k)
    [LocallyOfFiniteType s] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : k →+* K),
      Nat.card {y : {y : Sp K ⟶ X // y ≫ s = spMap σ} // below y.1 = x} = N := by sorry
