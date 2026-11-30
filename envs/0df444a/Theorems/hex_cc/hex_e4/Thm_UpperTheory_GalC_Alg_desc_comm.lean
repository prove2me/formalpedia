-- Prove2me | Theorems.hex_cc.hex_e4.Thm_UpperTheory_GalC_Alg_desc_comm
-- name    : UpperTheory.GalC.Alg.desc_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:27.800885+00:00
-- url     : https://prove2.me/theorems/cce48c65-4e09-42e4-8a42-61e2ab2bfcd2
-- title:
--   Alg: desc comm
-- statement:
--   The Alg construction uses the desc comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L128-L134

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
omit [IsDomain O]

theorem UpperTheory.GalC.Alg.desc_comm (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) (b : cutT T S) :
    desc T act S β h * cutAct T act S b = cutAct T act S b * desc T act S β h := by sorry
