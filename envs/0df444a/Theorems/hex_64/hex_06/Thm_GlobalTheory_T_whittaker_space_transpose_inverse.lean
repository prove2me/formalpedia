-- Prove2me | Theorems.hex_64.hex_06.Thm_GlobalTheory_T_whittaker_space_transpose_inverse
-- name    : GlobalTheory.T.whittaker_space_transpose_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:22:39.437706+00:00
-- url     : https://prove2.me/theorems/6406bb26-3200-5d9d-baa5-08d4e0b7d3f1
-- title:
--   T: whittaker space transpose inverse
-- statement:
--   The T construction uses the whittaker space transpose inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSpaceTransposeInverseStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSpaceTransposeInverseStatement.lean#L18-L19

import Mathlib
import Definitions.hex_04.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverse
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_5b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompatStatement
import Definitions.hex_f4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecayStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_21.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittaker_space_transpose_inverse : ∀ V : Submodule ℂ (G3 → ℂ), WhA V → WhA (tV V) := by sorry
