-- Prove2me | Theorems.hex_6c.hex_b5.Thm_GlobalTheory_CompanionTheory_RgEisSo_JIwaAd_dg_mem_kGL
-- name    : GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.dg_mem_kGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:32.771641+00:00
-- url     : https://prove2.me/theorems/6cb5d2e3-2380-55ae-b302-a592bcbf4eb7
-- title:
--   JIwa Ad: dg mem k GL
-- statement:
--   The JIwa Ad construction uses the dg mem k GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L51-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L51-L78

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
variable {E R : Type} [Field E] [CommRing R] (A : Ad E R)

theorem GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.dg_mem_kGL {ι : Type} [Fintype ι] [DecidableEq ι] (x : Rˣ) (h1 : (x : R) ∈ A.O)
    (h2 : ((x⁻¹ : Rˣ) : R) ∈ A.O) (h3 : ∀ w, ‖A.φ w x‖ = 1) : dg ι x ∈ A.kGL (ι ⊕ ι) := by sorry
