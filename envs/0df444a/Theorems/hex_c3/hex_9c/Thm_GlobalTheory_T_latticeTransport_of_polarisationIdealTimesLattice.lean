-- Prove2me | Theorems.hex_c3.hex_9c.Thm_GlobalTheory_T_latticeTransport_of_polarisationIdealTimesLattice
-- name    : GlobalTheory.T.latticeTransport_of_polarisationIdealTimesLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:38:33.179593+00:00
-- url     : https://prove2.me/theorems/c39c1165-419c-5264-a546-c8b782620977
-- title:
--   T: lattice Transport of polarisation Ideal Times Lattice
-- statement:
--   The T construction uses the lattice Transport of polarisation Ideal Times Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportOfPolarisationIdealTimesLatticeStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportOfPolarisationIdealTimesLatticeStatement.lean#L13-L14

import Mathlib
import Definitions.hex_d1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportOfPolarisationIdealTimesLattice
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportOfPolarisationIdealTimesLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeTransport_of_polarisationIdealTimesLattice : ∀ (D : D7) {k : ℕ} (Λ ΛT : Lt D.host.E k) (m : Matrix (Fin k) (Fin k) (AfE D)), IsAA Λ ΛT → IsMov m Λ Λ → IsMov m ΛT ΛT := by sorry
