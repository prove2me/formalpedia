-- Prove2me | Theorems.hex_d0.hex_60.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_restriction_le_open_frontier
-- name    : QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_restriction_le_open_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:18:25.149219+00:00
-- url     : https://prove2.me/theorems/d060731d-8d80-4b83-9c43-d0a1eaeb1d75
-- title:
--   Local Stabilizer Hamiltonian: bt Excess Energy restriction le open frontier
-- statement:
--   The Local Stabilizer Hamiltonian construction uses the bt Excess Energy restriction le open frontier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/StripLogicalPath.lean#L844-L891
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/StripLogicalPath.lean#L844-L891

import Definitions.hex_ee.hex_99.Def_QEC_Coding_Stabilizer_TwoDimensional_AlternatingStripDistance
import Definitions.hex_16.hex_5e.Def_QEC_Coding_Stabilizer_SupportEnergyBounds
import Definitions.hex_da.hex_8d.Def_QEC_Coding_Stabilizer_TwoDimensional_StripLogicalPath
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open PauliSymplectic
open scoped Classical
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
open QEC.Coding.StabilizerCode QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
variable {κ : Type*} [Fintype κ]

theorem QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_restriction_le_open_frontier
    {L r stripStart stripWidth n : Nat}
    (H : LocalStabilizerHamiltonian
      (ι := StripGeometry.Site L) (κ := κ))
    (hL : 0 < L) (hStripWidth : stripWidth ≤ r)
    (hRowLocal :
      StripGeometry.HasOpenRowIntervalGeneratorSupport H r)
    (Q : Binary (StripGeometry.Site L))
    (hQNormalizer : H.code.1.InBinaryNormalizer Q)
    (hQStrip :
      support Q ⊆
        StripGeometry.openVerticalInterval L stripStart stripWidth) :
    H.btExcessEnergy
        (Locality.restrictBinaryTo (StripGeometry.rowMajorPrefix L n) Q) ≤
      2 * r * r * H.participationBound := by sorry
