-- Prove2me | Theorems.hex_9f.hex_da.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_isConstituent_of_repIso
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.isConstituent_of_repIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:53.763191+00:00
-- url     : https://prove2.me/theorems/9fdae86f-a596-5a82-85b9-79386b165a88
-- title:
--   RT: is Constituent of rep Iso
-- statement:
--   The RT construction uses the is Constituent of rep Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L36-L55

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

theorem Formalism.MainNotions.PairedCharacterCondition.RT.isConstituent_of_repIso {τ : FDRep ℂ Γ} {ρ : Representation ℂ Γ V}
    {ρ' : Representation ℂ Γ W} (h : Formalism.IrreducibleCountingLemmas.TYPES.IsConstituent τ ρ) (hi : RepIso ρ ρ') :
    Formalism.IrreducibleCountingLemmas.TYPES.IsConstituent τ ρ' := by sorry
