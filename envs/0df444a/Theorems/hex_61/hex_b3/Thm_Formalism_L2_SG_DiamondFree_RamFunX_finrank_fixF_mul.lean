-- Prove2me | Theorems.hex_61.hex_b3.Thm_Formalism_L2_SG_DiamondFree_RamFunX_finrank_fixF_mul
-- name    : Formalism.L2.SG.DiamondFree.RamFunX.finrank_fixF_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:06:04.504349+00:00
-- url     : https://prove2.me/theorems/61b349ec-ab8e-5595-ae10-d88832716df0
-- title:
--   Ram Fun X: finrank fix F mul
-- statement:
--   The Ram Fun X construction uses the finrank fix F mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/DiamondFree.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/DiamondFree.lean#L69-L78

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
variable [CharZero K]
variable [FiniteDimensional K M]

theorem Formalism.L2.SG.DiamondFree.RamFunX.finrank_fixF_mul (i : ι) :
    finrank K (fixF K G M i) * Fintype.card (G i) = finrank K ((∀ i, G i) → M) := by sorry
