-- Prove2me | Theorems.hex_8c.hex_a4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idem_sum_zero
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.idem_sum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:56:18.515503+00:00
-- url     : https://prove2.me/theorems/8ca4c5ce-1a92-59d4-b5ea-f3cc69759d95
-- title:
--   Level Group Lemmas: idem sum zero
-- statement:
--   The Level Group Lemmas construction uses the idem sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L23-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartDetAtInvInt.lean#L23-L61

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Fin.LevelGroupLemmas.idem_sum_zero {K R ι : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R] (s : Finset ι) (p : ι → R)
    (hp : ∀ i ∈ s, IsIdempotentElem (p i)) (h : ∑ i ∈ s, p i = 0) : ∀ i ∈ s, p i = 0 := by sorry
