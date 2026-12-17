-- Prove2me | Theorems.hex_ba.hex_96.Thm_GlobalTheory_GrassTop_intGr_C_mul
-- name    : GlobalTheory.GrassTop.intGr_C_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:07:15.220457+00:00
-- url     : https://prove2.me/theorems/ba96e0b6-ae03-598b-be10-d743bced40bf
-- title:
--   Grass Top: int Gr C mul
-- statement:
--   The Grass Top construction uses the int Gr C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactDualLinearFormFlagDegreePointClass.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactDualLinearFormFlagDegreePointClass.lean#L61-L72

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_73.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernNeZero
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZeroStatement
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRootsStatement
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmTypeStatement
import Definitions.hex_e2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfMulIsHomogeneousOfNeZeroRightStatement
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqFlagDegreeWeightStatement
import Definitions.hex_f7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdealStatement
import Definitions.hex_6e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralPointClassEqOneStatement
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClassStatement
import Definitions.hex_8b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactDualLinearFormFlagDegreePointClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GrassTop
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical

theorem GlobalTheory.GrassTop.intGr_C_mul {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (c : ℝ) (A : MvPolynomial ((E →+* ℂ) × ℕ) ℝ) : intGr H Dw (C c * A) = c * intGr H Dw A := by sorry
