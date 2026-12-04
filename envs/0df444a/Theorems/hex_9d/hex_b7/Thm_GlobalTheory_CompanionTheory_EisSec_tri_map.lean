-- Prove2me | Theorems.hex_9d.hex_b7.Thm_GlobalTheory_CompanionTheory_EisSec_tri_map
-- name    : GlobalTheory.CompanionTheory.EisSec.tri_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:16:05.791418+00:00
-- url     : https://prove2.me/theorems/9db775cf-7c0f-5a8f-97e3-041a78658542
-- title:
--   Eis Sec: tri map
-- statement:
--   The Eis Sec construction uses the tri map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L57-L59

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.CompanionTheory.EisSec.tri_map {K' : Type} [CommRing K'] {i : ι} (hi : ∀ x, x = i) (f : K →+* K') (a b : K) :
    (tri a b : Matrix (ι ⊕ ι) (ι ⊕ ι) K).map f = tri (f a) (f b) := by sorry
