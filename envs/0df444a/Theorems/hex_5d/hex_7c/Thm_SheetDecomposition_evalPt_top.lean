-- Prove2me | Theorems.hex_5d.hex_7c.Thm_SheetDecomposition_evalPt_top
-- name    : SheetDecomposition.evalPt_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:18:48.842336+00:00
-- url     : https://prove2.me/theorems/5d7cb089-8d23-54b5-a6c0-f18b01666ed7
-- title:
--   Sheet Decomposition: eval Pt top
-- statement:
--   The Sheet Decomposition construction uses the eval Pt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifCoord.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifCoord.lean#L16-L20

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin

theorem SheetDecomposition.evalPt_top {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (r : Γ(Sp R, ⊤)) :
    evalPt (spMap φ) ⊤ le_rfl r = φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r) := by sorry
