-- Prove2me | Theorems.hex_c9.hex_b9.Thm_Formalism_L2_SG_Pf_Tau_lattice_common_denominator
-- name    : Formalism.L2.SG.Pf.Tau.lattice_common_denominator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:43.102294+00:00
-- url     : https://prove2.me/theorems/c9b991e4-b32e-563f-bf1e-625feb6203f6
-- title:
--   Tau: lattice common denominator
-- statement:
--   The Tau construction uses the lattice common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/LatticeVectorsBoundedBelow.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/LatticeVectorsBoundedBelow.lean#L48-L50

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_22.hex_8f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfFinitelyGenerated
import Definitions.hex_29.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_LatticeVectorsBoundedBelow
import Theorems.hex_30.hex_d7.Thm_UpperTheory_Reformulated_B_LatticeCoordinatesCommonDenominator_lattice_common_denominator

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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

theorem Formalism.L2.SG.Pf.Tau.lattice_common_denominator (I : AutInst) : ∃ b : 𝓞 I.E, b ≠ 0 ∧
    ∀ y ∈ I.L, ∀ i, ∃ c : 𝓞 I.E, (c : I.E) = (b : I.E) * y i := by sorry
