-- Prove2me | Theorems.hex_4f.hex_0e.Thm_GlobalTheory_CompanionTheory_EisSec_dg_tri
-- name    : GlobalTheory.CompanionTheory.EisSec.dg_tri
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:25:01.321244+00:00
-- url     : https://prove2.me/theorems/4f0e8b9c-8fd7-5a98-92d1-df82199b4713
-- title:
--   Eis Sec: dg tri
-- statement:
--   The Eis Sec construction uses the dg tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L80-L83

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisSec.dg_tri {i : ι} (hi : ∀ x, x = i) (v : Kˣ) (g : GL (ι ⊕ ι) K) (a b : K)
    (h : (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) = tri a b) :
    (((dg ι v)⁻¹ * g * dg ι v : GL (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) = tri a (b * v) := by sorry
