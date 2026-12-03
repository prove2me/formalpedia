-- Prove2me | Theorems.hex_73.hex_79.Thm_Formalism_L2_Col_exists_theta
-- name    : Formalism.L2.Col.exists_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:42.131658+00:00
-- url     : https://prove2.me/theorems/737908ce-5d89-580d-ad15-85ba9c3504a4
-- title:
--   Col: exists theta
-- statement:
--   The Col construction uses the exists theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L377-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L377-L388

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV

theorem Formalism.L2.Col.exists_theta {A : Type} [CommRing A] [Finite A] {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p) :
    ∃ θ : Aˣ →* (ZMod p)ˣ, Function.Surjective θ ∧
      ∀ (a : (ZMod p)ˣ) (x : Aˣ), (x : A) = (((a : ZMod p).val : ℕ) : A) → θ x = a := by sorry
