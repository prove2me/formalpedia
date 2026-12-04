-- Prove2me | Theorems.hex_79.hex_4f.Thm_Formalism_IndefR_Mi_entry_le_sum
-- name    : Formalism.IndefR.Mi.entry_le_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:01:56.338717+00:00
-- url     : https://prove2.me/theorems/794f5888-04ad-505a-93f4-b198ef85a503
-- title:
--   Mi: entry le sum
-- statement:
--   The Mi construction uses the entry le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L27-L31

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}

theorem Formalism.IndefR.Mi.entry_le_sum {m n : ℕ} (f : Fin m → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i : Fin m) (j : Fin n) :
    f i j ≤ ∑ i', ∑ j', f i' j' := by sorry
