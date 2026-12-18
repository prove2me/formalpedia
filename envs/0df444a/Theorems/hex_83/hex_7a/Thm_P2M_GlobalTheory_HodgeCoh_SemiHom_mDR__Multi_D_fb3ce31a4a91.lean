-- Prove2me | Theorems.hex_83.hex_7a.Thm_P2M_GlobalTheory_HodgeCoh_SemiHom_mDR__Multi_D_fb3ce31a4a91
-- name    : P2M_GlobalTheory_HodgeCoh_SemiHom_mDR__Multi_D_fb3ce31a4a91
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:13:59.582497+00:00
-- url     : https://prove2.me/theorems/837a38ce-ee23-58e0-b9b2-2ff3678ef5fb
-- title:
--   P2 M Global Theory Hodge Coh Semi Hom m DR  Multi D fb3ce31a4a91: P2 M Global Theory Hodge Coh Semi Hom m DR  Multi D fb3ce31a4a91
-- statement:
--   The P2 M Global Theory Hodge Coh Semi Hom m DR  Multi D fb3ce31a4a91 construction uses the P2 M Global Theory Hodge Coh Semi Hom m DR  Multi D fb3ce31a4a91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericGermDifferentialFormPullbackDominant.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericGermDifferentialFormPullbackDominant.lean#L51-L59

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermSecRestrictGlobalAlgebraMap
import Definitions.hex_7a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {R R' R'' B B' B'' : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing R'] [CommRing B'] [Algebra R' B'] [CommRing R''] [CommRing B''] [Algebra R'' B'']

theorem P2M_GlobalTheory_HodgeCoh_SemiHom_mDR__Multi_D_fb3ce31a4a91 {σ : R →+* R'} {α : B →+* B'} (h : SemiHom σ α) (q : ℕ) (v : Fin q → B) :
    h.mDR (ExteriorAlgebra.ιMulti B q fun i => D R B (v i)) =
      ExteriorAlgebra.ιMulti B' q fun i => D R' B' (α (v i)) := by sorry

alias «GlobalTheory».«HodgeCoh».«SemiHom».«mDR_ιMulti_D» := P2M_GlobalTheory_HodgeCoh_SemiHom_mDR__Multi_D_fb3ce31a4a91
