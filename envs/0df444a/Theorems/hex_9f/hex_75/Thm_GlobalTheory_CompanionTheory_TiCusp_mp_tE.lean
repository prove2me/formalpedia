-- Prove2me | Theorems.hex_9f.hex_75.Thm_GlobalTheory_CompanionTheory_TiCusp_mp_tE
-- name    : GlobalTheory.CompanionTheory.TiCusp.mp_tE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:32.795914+00:00
-- url     : https://prove2.me/theorems/9f75a4b4-23c7-5317-b22e-ca71054eb4e8
-- title:
--   Ti Cusp: mp t E
-- statement:
--   The Ti Cusp construction uses the mp t E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L90-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L90-L109

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiCusp
variable {r s : ℕ} {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.TiCusp.mp_tE (h : r + s = 3) :
    MeasurePreserving (tE h) (unipMeasure ℚ 3 r) (unipMeasure ℚ 3 s) := by sorry
