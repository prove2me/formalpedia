-- Prove2me | Theorems.hex_b0.hex_e5.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_repIso_symm
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.repIso_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:08.859926+00:00
-- url     : https://prove2.me/theorems/b0e50d6a-8062-5da4-a694-05ba37fd92be
-- title:
--   RT: rep Iso symm
-- statement:
--   The RT construction uses the rep Iso symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L21-L27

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
open Formalism.IrreducibleCountingLemmas.TYPES (RepIso)
variable {Γ : Type} [Group Γ]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

theorem Formalism.MainNotions.PairedCharacterCondition.RT.repIso_symm {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W} (h : RepIso ρ ρ') :
    RepIso ρ' ρ := by sorry
