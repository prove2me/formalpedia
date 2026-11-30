-- Prove2me | Theorems.hex_c9.hex_5b.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_ofIrr_inj
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.ofIrr_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:45:36.133696+00:00
-- url     : https://prove2.me/theorems/c95b7c53-ffb6-4494-8d0c-ae0edbd4cbd7
-- title:
--   RT: of Irr inj
-- statement:
--   The RT construction uses the of Irr inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L179-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L179-L183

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

theorem Formalism.MainNotions.PairedCharacterCondition.RT.ofIrr_inj {g : ℕ} (L : LzData g) {a : ℕ} {τ σ : L.Irr a} (h : L.ofIrr τ = L.ofIrr σ) :
    τ = σ := by sorry
