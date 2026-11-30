-- Prove2me | Theorems.hex_9e.hex_7a.Thm_UpperTheory_GalC_Alg_qK_mem
-- name    : UpperTheory.GalC.Alg.qK_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:37.522985+00:00
-- url     : https://prove2.me/theorems/9e7a152c-549a-4ff4-bbd8-79c8967a0641
-- title:
--   Alg: q K mem
-- statement:
--   The Alg construction uses the q K mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L171-L176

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

theorem UpperTheory.GalC.Alg.qK_mem {x : S} {v : FractionRing O ⊗[O] M} (hv : v ∈ heckeEig T act x.1) :
    qK T act S v ∈ heckeEig (cutT T S) (cutAct T act S) x := by sorry
