-- Prove2me | Theorems.hex_8f.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_span_sat_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.span_sat_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:49:31.802125+00:00
-- url     : https://prove2.me/theorems/8f01ac5d-a9b4-597c-b61d-3f42f77a936d
-- title:
--   Fin Frame: span sat iff
-- statement:
--   The Fin Frame construction uses the span sat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L36-L47

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.span_sat_iff (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime] {N G : Submodule A M} (h1 : N ≤ G) (h2 : G ≤ sat 𝔭 N) (x : M) :
    x ∈ Submodule.span A {x | ∃ s ∉ 𝔭, s • x ∈ G} ↔ ∃ t ∉ 𝔭, t • x ∈ N := by sorry
