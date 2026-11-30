-- Prove2me | Theorems.hex_90.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DetNef_deg_gen
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.DetNef.deg_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:19.156181+00:00
-- url     : https://prove2.me/theorems/906d955b-474e-5778-a932-1c86733ab5d3
-- title:
--   Det Nef: deg gen
-- statement:
--   The Det Nef construction uses the deg gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenOfUnit.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenOfUnit.lean#L84-L87

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerDegree
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFrameGen
import Definitions.hex_77.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenOfUnit
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DetNef
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.DetNef.deg_gen {Λ : Lat ξ Ω} {a : K → ℤ} {e : Ω} (h : Λ.IsDegOn Set.univ y a e) {c : (k : K) → J k}
    (hc : InChart ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c p) :
    Λ.IsGenAt p ((∏ k, y ⟨k, c k⟩ ^ a k) * e) := by sorry
