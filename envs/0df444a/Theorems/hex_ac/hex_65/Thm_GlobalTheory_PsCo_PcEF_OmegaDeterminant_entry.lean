-- Prove2me | Theorems.hex_ac.hex_65.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_entry
-- name    : GlobalTheory.PsCo.PcEF.OmegaDeterminant.entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:31.597249+00:00
-- url     : https://prove2.me/theorems/ac65c0f7-3b23-5dcc-9f63-3d434472c382
-- title:
--   Omega Determinant: entry
-- statement:
--   The Omega Determinant construction uses the entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L59-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L59-L91

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
import Theorems.hex_78.hex_a3.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.OmegaDeterminant
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.OmegaDeterminant.entry {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) (x z : Mode ε) :
    ∑ y : Mode ε, (if x.1.2 = y.1.2 then k x.1.1 y.1.1 else 0) *
      ((if y.1.2 = z.1.2 then star (k z.1.1 y.1.1) else 0) -
        (if y.1.1 = z.1.1 then star (k y.1.2 z.1.2) else 0)) =
    (if x = z then 1 else 0) - k x.1.1 z.1.1 * star (k x.1.2 z.1.2) := by sorry
