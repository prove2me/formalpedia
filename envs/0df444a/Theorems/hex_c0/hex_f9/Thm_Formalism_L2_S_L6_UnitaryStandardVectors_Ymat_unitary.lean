-- Prove2me | Theorems.hex_c0.hex_f9.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_Ymat_unitary
-- name    : Formalism.L2.S.L6.UnitaryStandardVectors.Ymat_unitary
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:38:19.838818+00:00
-- url     : https://prove2.me/theorems/c0f9aea4-1537-4a87-a8af-00b12c6e3853
-- title:
--   Unitary Standard Vectors: Ymat unitary
-- statement:
--   The Unitary Standard Vectors construction uses the Ymat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RankUpdateMul.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RankUpdateMul.lean#L29-L63

import Mathlib
import Definitions.hex_b5.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RankUpdateMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.S.L6.UnitaryStandardVectors.Ymat_unitary (J : Matrix n n ℂ) (hJ : Jᴴ = J) (W : Matrix n ι ℂ) (M : Matrix ι ι ℂ)
    (hΓ : IsUnit (Wᴴ * J * W).det) (hM : (1 + M)ᴴ * (Wᴴ * J * W) * (1 + M) = Wᴴ * J * W) :
    (Ymat J W M)ᴴ * J * Ymat J W M = J := by sorry
