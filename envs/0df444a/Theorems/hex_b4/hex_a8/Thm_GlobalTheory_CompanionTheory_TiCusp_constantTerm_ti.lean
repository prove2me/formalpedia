-- Prove2me | Theorems.hex_b4.hex_a8.Thm_GlobalTheory_CompanionTheory_TiCusp_constantTerm_ti
-- name    : GlobalTheory.CompanionTheory.TiCusp.constantTerm_ti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:20.754498+00:00
-- url     : https://prove2.me/theorems/b4a8b228-b499-55ca-922b-4cff8687a730
-- title:
--   Ti Cusp: constant Term ti
-- statement:
--   The Ti Cusp construction uses the constant Term ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L138-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L138-L150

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

theorem GlobalTheory.CompanionTheory.TiCusp.constantTerm_ti {φ : G3 → ℂ} (hφ : IsLeftInvariant φ) (h : r + s = 3) (g : G3) :
    constantTerm r (fun g : G3 => φ (ti g)) g = constantTerm s φ (w3 * ti g) := by sorry
