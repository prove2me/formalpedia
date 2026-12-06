-- Prove2me | Theorems.hex_8a.hex_b0.Thm_GlobalTheory_CompanionTheory_FormalAlg_schemes_of_closedProj
-- name    : GlobalTheory.CompanionTheory.FormalAlg.schemes_of_closedProj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:34:46.521574+00:00
-- url     : https://prove2.me/theorems/8ab0d5e2-a0bf-574b-ad1f-efd91f2254af
-- title:
--   Formal Alg: schemes of closed Proj
-- statement:
--   The Formal Alg construction uses the schemes of closed Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalAlgebraisationSchemes.lean#L63-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalAlgebraisationSchemes.lean#L63-L128

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_7a.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLiftingOfSectionsStatement
import Definitions.hex_17.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleConsecutiveVeryAmpleStatement
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleTensorPowerSectionsStatement
import Definitions.hex_c9.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleUnionSectionsStatement
import Definitions.hex_42.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystemStatement
import Definitions.hex_8e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelationsStatement
import Definitions.hex_4f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifferenceStatement
import Definitions.hex_65.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackTwistIsoDifferenceStatement
import Definitions.hex_f8.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalAlgebraisationSchemes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
open GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.schemes_of_closedProj : GEClosedProj → GlobalTheory.Published.FormalAlgebraisation.Schemes := by sorry
