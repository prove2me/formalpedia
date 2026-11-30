-- Prove2me | Theorems.hex_61.hex_3a.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_repIso_trans
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.repIso_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:27.419803+00:00
-- url     : https://prove2.me/theorems/613a6608-f829-5a83-885f-f1feefc102b2
-- title:
--   RT: rep Iso trans
-- statement:
--   The RT construction uses the rep Iso trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L29-L34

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

theorem Formalism.MainNotions.PairedCharacterCondition.RT.repIso_trans {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W}
    {ρ'' : Representation ℂ Γ U} (h : RepIso ρ ρ') (h' : RepIso ρ' ρ'') : RepIso ρ ρ'' := by sorry
