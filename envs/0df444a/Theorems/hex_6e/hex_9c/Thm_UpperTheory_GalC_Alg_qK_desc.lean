-- Prove2me | Theorems.hex_6e.hex_9c.Thm_UpperTheory_GalC_Alg_qK_desc
-- name    : UpperTheory.GalC.Alg.qK_desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:22.858615+00:00
-- url     : https://prove2.me/theorems/6e9c45b1-945f-4cff-a2fe-9a242d2e29a1
-- title:
--   Alg: q K desc
-- statement:
--   The Alg construction uses the q K desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L123-L125

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)

theorem UpperTheory.GalC.Alg.qK_desc (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) (v : FractionRing O ⊗[O] M) :
    (desc T act S β h).baseChange (FractionRing O) (qK T act S v) =
      qK T act S (β.baseChange (FractionRing O) v) := by sorry
