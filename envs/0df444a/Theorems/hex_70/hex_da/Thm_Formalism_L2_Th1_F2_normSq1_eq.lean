-- Prove2me | Theorems.hex_70.hex_da.Thm_Formalism_L2_Th1_F2_normSq1_eq
-- name    : Formalism.L2.Th1.F2.normSq1_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:38.493191+00:00
-- url     : https://prove2.me/theorems/70da1cbf-5781-5613-8d2a-ea81ef8576c1
-- title:
--   F2: norm Sq1 eq
-- statement:
--   The F2 construction uses the norm Sq1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L72-L80

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.normSq1_eq (L : PeriodPair) (G : ℂ → ℂ) :
    ∃ Fd, IsAddFundamentalDomain L.lattice.toAddSubgroup Fd volume ∧
      normSq1 L.lattice.toAddSubgroup G = (F.area L)⁻¹ * ∫ z in Fd, dens L.lattice.toAddSubgroup G z := by sorry
