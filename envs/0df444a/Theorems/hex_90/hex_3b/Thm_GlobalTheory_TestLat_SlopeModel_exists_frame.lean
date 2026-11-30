-- Prove2me | Theorems.hex_90.hex_3b.Thm_GlobalTheory_TestLat_SlopeModel_exists_frame
-- name    : GlobalTheory.TestLat.SlopeModel.exists_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:30.077284+00:00
-- url     : https://prove2.me/theorems/903b1f66-7ead-570c-9af8-9f27c16e631b
-- title:
--   Slope Model: exists frame
-- statement:
--   The Slope Model construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/IsCyclotomicExtensionFourSlopeModelField.lean#L14-L23

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel

theorem GlobalTheory.TestLat.SlopeModel.exists_frame {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosDef) :
    ∃ X : Matrix (Fin N) (Fin N) ℂ, IsUnit X.det ∧ (X⁻¹)ᴴ * X⁻¹ = H := by sorry
