-- Prove2me | Theorems.hex_5c.hex_48.Thm_GlobalTheory_T_support_product_over_places
-- name    : GlobalTheory.T.support_product_over_places
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:49.368825+00:00
-- url     : https://prove2.me/theorems/5c48a112-2b9e-5e9d-9ce6-7bd1a8fbc842
-- title:
--   T: support product over places
-- statement:
--   The T construction uses the support product over places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlacesStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportProductOverPlacesStatement.lean#L9-L12

import Mathlib
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0b.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.support_product_over_places : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (N : Set (Q d β (AF F))), (1 : Q d β (AF F)) ∈ N →
  (∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) → (∀ u : Pl F, SuppAt d β {u} ⊆ N) →
  ∀ T : Finset (Pl F), SuppAt d β (T : Set (Pl F)) ⊆ N := by sorry
