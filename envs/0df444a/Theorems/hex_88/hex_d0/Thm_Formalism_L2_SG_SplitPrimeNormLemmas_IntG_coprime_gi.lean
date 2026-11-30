-- Prove2me | Theorems.hex_88.hex_d0.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_coprime_gi
-- name    : Formalism.L2.SG.SplitPrimeNormLemmas.IntG.coprime_gi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:01:34.837851+00:00
-- url     : https://prove2.me/theorems/88d06110-4b3f-4a01-9029-f5934e43f6dc
-- title:
--   Int G: coprime gi
-- statement:
--   The Int G construction uses the coprime gi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresInt.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresInt.lean#L58-L62

import Mathlib
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.SplitPrimeNormLemmas.IntG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.SplitPrimeNormLemmas.IntG.coprime_gi (i : Fin 2) : Nat.Coprime (Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.F))) (D.host.g i) := by sorry
