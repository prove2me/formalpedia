-- Prove2me | Theorems.hex_69.hex_fb.Thm_GlobalTheory_CompanionTheory_TiCusp_tX_add
-- name    : GlobalTheory.CompanionTheory.TiCusp.tX_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:27.81788+00:00
-- url     : https://prove2.me/theorems/69fb2d0a-bfc4-5d4a-b67e-5a05f3e398cf
-- title:
--   Ti Cusp: t X add
-- statement:
--   The Ti Cusp construction uses the t X add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L41-L43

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

theorem GlobalTheory.CompanionTheory.TiCusp.tX_add (h : r + s = 3) (X Y : UPos 3 r → R) : tX h (X + Y) = tX h X + tX h Y := by sorry
