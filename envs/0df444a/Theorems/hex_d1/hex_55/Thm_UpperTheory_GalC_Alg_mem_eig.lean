-- Prove2me | Theorems.hex_d1.hex_55.Thm_UpperTheory_GalC_Alg_mem_eig
-- name    : UpperTheory.GalC.Alg.mem_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:30.191246+00:00
-- url     : https://prove2.me/theorems/d1558fe9-127e-550a-9a62-c02818cca22e
-- title:
--   Alg: mem eig
-- statement:
--   The Alg construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L136-L138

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

theorem UpperTheory.GalC.Alg.mem_eig {x : X} {v : FractionRing O ⊗[O] M} : v ∈ heckeEig T act x ↔
    ∀ f : T, (act f).baseChange (FractionRing O) v = algebraMap O (FractionRing O) ((f : X → O) x) • v := by sorry
