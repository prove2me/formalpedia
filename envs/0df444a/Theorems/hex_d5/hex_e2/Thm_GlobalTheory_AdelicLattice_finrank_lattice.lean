-- Prove2me | Theorems.hex_d5.hex_e2.Thm_GlobalTheory_AdelicLattice_finrank_lattice
-- name    : GlobalTheory.AdelicLattice.finrank_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:09.162426+00:00
-- url     : https://prove2.me/theorems/d5e2ebca-9d89-5a57-be95-691400eb662c
-- title:
--   Adelic Lattice: finrank lattice
-- statement:
--   The Adelic Lattice construction uses the finrank lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L125-L126

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice

theorem GlobalTheory.AdelicLattice.finrank_lattice (I : AutInst) : Module.finrank (𝓞 I.E) I.L = I.n := by sorry
