-- Prove2me | Theorems.hex_92.hex_c3.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_SquareSplitPairs_homL_mul_pres
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.homL_mul_pres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:50:45.333343+00:00
-- url     : https://prove2.me/theorems/92c3c8b4-379c-5152-8a7f-b379399ced76
-- title:
--   Square Split Pairs: hom L mul pres
-- statement:
--   The Square Split Pairs construction uses the hom L mul pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqLMat.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqLMat.lean#L41-L47

import Definitions.hex_6d.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLInput
import Definitions.hex_e2.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLMat
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.homL_mul_pres {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {e : Matrix (Fin N') (Fin N') D.host.E}
    (he : ∀ y ∈ L', e *ᵥ y ∈ L') {A : Matrix (Fin N') (Fin N) D.host.E} (hA : A ∈ TaylorLogMetric.homL D L L') :
    e * A ∈ TaylorLogMetric.homL D L L' := by sorry
