-- Prove2me | Theorems.hex_c1.hex_03.Thm_Formalism_L2_SG_Pf_tens_mem_of
-- name    : Formalism.L2.SG.Pf.tens_mem_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:46:32.044117+00:00
-- url     : https://prove2.me/theorems/c10344c1-4937-4fed-af0d-96bec2658477
-- title:
--   Pf: tens mem of
-- statement:
--   The Pf construction uses the tens mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RowsBij.lean#L119-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RowsBij.lean#L119-L151

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]

theorem Formalism.L2.SG.Pf.tens_mem_of (tens : (∀ i, H i) → Hs) (htin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (M : Submodule ℂ Hs) (hM : IsClosed (M : Set Hs)) (A : ∀ i, Set (H i))
    (hA : ∀ i, (Submodule.span ℂ (A i)).topologicalClosure = ⊤)
    (h0 : ∀ x : ∀ i, H i, (∀ i, x i ∈ A i) → tens x ∈ M) : ∀ x, tens x ∈ M := by sorry
