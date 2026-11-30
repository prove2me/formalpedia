-- Prove2me | Theorems.hex_94.hex_ea.Thm_GlobalTheory_Mem_DualBC_hform_eq
-- name    : GlobalTheory.Mem.DualBC.hform_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:07.341588+00:00
-- url     : https://prove2.me/theorems/94ea9c72-bc82-4162-910a-c8f012ab7ef4
-- title:
--   Dual BC: hform eq
-- statement:
--   The Dual BC construction uses the hform eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianDualLatticeBaseChange.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianDualLatticeBaseChange.lean#L23-L29

import Mathlib
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDualLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DualBC
variable {K : Type} [Field K] [NumberField K] [StarRing K]
omit [NumberField K]

theorem GlobalTheory.Mem.DualBC.hform_eq {d : ℕ} (H : Matrix (Fin d) (Fin d) K) (x y : Fin d → K) :
    Formalism.DivisionValues.hform H x y = ∑ j, star (x j) * (H.mulVec y) j := by sorry
