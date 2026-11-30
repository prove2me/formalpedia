-- Prove2me | Theorems.hex_95.hex_56.Thm_UpperTheory_GalC_Alg_act_mul_K
-- name    : UpperTheory.GalC.Alg.act_mul_K
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:40:57.158844+00:00
-- url     : https://prove2.me/theorems/9556af20-2893-492c-bf8c-6633eee03b7d
-- title:
--   Alg: act mul K
-- statement:
--   The Alg construction uses the act mul K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L155-L157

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

theorem UpperTheory.GalC.Alg.act_mul_K (f g : T) (v : FractionRing O ⊗[O] M) : (act f).baseChange (FractionRing O) ((act g).baseChange (FractionRing O) v) =
    (act (f * g)).baseChange (FractionRing O) v := by sorry
