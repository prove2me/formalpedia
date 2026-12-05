-- Prove2me | Theorems.hex_b1.hex_be.Thm_GlobalTheory_T_congruenceModPrime_of_polarisationIdealTimesLattice
-- name    : GlobalTheory.T.congruenceModPrime_of_polarisationIdealTimesLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:24:45.104431+00:00
-- url     : https://prove2.me/theorems/b1be092c-17dc-5978-b349-5409264a6723
-- title:
--   T: congruence Mod Prime of polarisation Ideal Times Lattice
-- statement:
--   The T construction uses the congruence Mod Prime of polarisation Ideal Times Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CongruenceModPrimeOfPolarisationIdealTimesLatticStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CongruenceModPrimeOfPolarisationIdealTimesLatticStatement.lean#L13-L14

import Mathlib
import Definitions.hex_09.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLattic
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLatticStatement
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

theorem GlobalTheory.T.congruenceModPrime_of_polarisationIdealTimesLattice : ∀ (D : D7) {k : ℕ} (Λ ΛT : Lt D.host.E k) (P : Ideal (𝓞 D.host.E)), P.IsPrime → IsAA Λ ΛT → ∀ m : Matrix (Fin k) (Fin k) (AfE D), (∀ u ∈ hatV Λ, m *ᵥ u - u ∈ hatV (P • Λ)) → ∃ b : 𝓞 D.host.E, b ∉ P ∧ ∀ u ∈ hatV ΛT, ((1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E)) • (m *ᵥ u - u) ∈ hatV (P • ΛT) := by sorry
