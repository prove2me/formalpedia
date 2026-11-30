-- Prove2me | Theorems.hex_49.hex_73.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_valAt__spMap_comp_828686ce80aa
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_valAt__spMap_comp_828686ce80aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:01:22.80361+00:00
-- url     : https://prove2.me/theorems/4973ed64-8a20-563f-aec2-c38a15260dec
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Fam Ex val At  sp Map comp 828686ce80aa: P2 M Global Theory Companion Theory Ar Cusp Fam Ex val At  sp Map comp 828686ce80aa
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Fam Ex val At  sp Map comp 828686ce80aa construction uses the P2 M Global Theory Companion Theory Ar Cusp Fam Ex val At  sp Map comp 828686ce80aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicFamilyConjugate.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicFamilyConjugate.lean#L29-L40

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_72.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicFamilyConjugate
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_valAt__spMap_comp_828686ce80aa {X : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Sp ℂ ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.valAt' (spMap σ ≫ x) U f = σ (ReciprocityTheory.ChartRestriction.G.Geo.Tor.valAt' x U f) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«FamEx».«valAt'_spMap_comp» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_valAt__spMap_comp_828686ce80aa
