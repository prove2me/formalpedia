-- Prove2me | Theorems.hex_50.hex_e7.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admHC_of_GL_types
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.admHC_of_GL_types
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:53.325462+00:00
-- url     : https://prove2.me/theorems/50e73339-d7c2-5421-a7f5-f3d9cdb4c6eb
-- title:
--   RT: adm HC of GL types
-- statement:
--   The RT construction uses the adm HC of GL types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L321-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L321-L324

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7}

theorem Formalism.MainNotions.PairedCharacterCondition.RT.admHC_of_GL_types (P : Pend D)
    (h : ∀ k : Fin 2, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      TypesHC (D.host.g k))
    (hT : LzCompatibility P) : HarishChandraLabels P := by sorry
