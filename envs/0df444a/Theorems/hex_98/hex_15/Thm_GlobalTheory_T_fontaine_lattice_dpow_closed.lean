-- Prove2me | Theorems.hex_98.hex_15.Thm_GlobalTheory_T_fontaine_lattice_dpow_closed
-- name    : GlobalTheory.T.fontaine_lattice_dpow_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:47:30.010481+00:00
-- url     : https://prove2.me/theorems/9815c23b-5ae5-562e-baec-749cf8f0b05f
-- title:
--   T: fontaine lattice dpow closed
-- statement:
--   The T construction uses the fontaine lattice dpow closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosed
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fontaine_lattice_dpow_closed : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ), Lat.DPClosed (Lat.ι (Lat.fk l k) (xi0 l) l M) (Lat.γB (Lat.fk l k) (xi0 l)) := by sorry
