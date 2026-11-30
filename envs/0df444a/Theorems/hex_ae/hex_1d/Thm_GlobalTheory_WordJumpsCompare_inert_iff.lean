-- Prove2me | Theorems.hex_ae.hex_1d.Thm_GlobalTheory_WordJumpsCompare_inert_iff
-- name    : GlobalTheory.WordJumpsCompare.inert_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:46:29.749161+00:00
-- url     : https://prove2.me/theorems/ae1d4952-9764-5505-adcc-e6db990887d6
-- title:
--   Word Jumps Compare: inert iff
-- statement:
--   The Word Jumps Compare construction uses the inert iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiCrysOfConstituent.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiCrysOfConstituent.lean#L17-L17

import Mathlib
import Definitions.hex_9a.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnramifiedLatticeEmbeddings
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineWindowLifts
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WordJumpsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7)

theorem GlobalTheory.WordJumpsCompare.inert_iff (l : ℕ) : CrystallineWindowLifts.InertInK D l ↔ UnramifiedCrystallineInputs.InertInK D.host l := by sorry
