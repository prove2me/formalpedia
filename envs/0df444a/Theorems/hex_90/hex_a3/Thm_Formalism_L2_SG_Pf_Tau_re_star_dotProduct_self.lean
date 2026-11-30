-- Prove2me | Theorems.hex_90.hex_a3.Thm_Formalism_L2_SG_Pf_Tau_re_star_dotProduct_self
-- name    : Formalism.L2.SG.Pf.Tau.re_star_dotProduct_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:28:27.723728+00:00
-- url     : https://prove2.me/theorems/90a38458-0ea4-44c2-8400-1689f5b0b87a
-- title:
--   Tau: re star dot Product self
-- statement:
--   The Tau construction uses the re star dot Product self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/ExistsMulMulConjTransposeEqOne.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/ExistsMulMulConjTransposeEqOne.lean#L17-L22

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau

theorem Formalism.L2.SG.Pf.Tau.re_star_dotProduct_self {m : ℕ} (z : Fin m → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i, ‖z i‖ ^ 2 := by sorry
