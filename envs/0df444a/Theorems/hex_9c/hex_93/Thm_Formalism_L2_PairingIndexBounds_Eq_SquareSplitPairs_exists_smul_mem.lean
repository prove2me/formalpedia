-- Prove2me | Theorems.hex_9c.hex_93.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_exists_smul_mem
-- name    : Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:18:17.359405+00:00
-- url     : https://prove2.me/theorems/9c93ba75-a7d5-54c7-9abf-e704dc2d693e
-- title:
--   Square Split Pairs: exists smul mem
-- statement:
--   The Square Split Pairs construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/ExistsNOne.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SquareSplitPairs/ExistsNOne.lean#L21-L24

import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
import Definitions.hex_92.hex_78.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemLattice
import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_ExistsNOne
import Theorems.hex_ca.hex_b1.Thm_UpperTheory_Reformulated_B_ExistsIntegerSmulMemOfSpanEqTop_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq
variable {D : D7}

theorem Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.exists_smul_mem {N : ℕ} {L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (hsp : Submodule.span D.host.E (L₁ : Set (Fin N → D.host.E)) = ⊤) (x : Fin N → D.host.E) :
    ∃ n : 𝓞 D.host.E, n ≠ 0 ∧ (n : D.host.E) • x ∈ L₁ := by sorry
