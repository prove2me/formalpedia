-- Prove2me | Theorems.hex_a9.hex_d9.Thm_GlobalTheory_T_hecke_character_of_idele_class
-- name    : GlobalTheory.T.hecke_character_of_idele_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:10:12.185637+00:00
-- url     : https://prove2.me/theorems/a9d9d0da-7cab-5b61-bce8-24001f88de45
-- title:
--   T: hecke character of idele class
-- statement:
--   The T construction uses the hecke character of idele class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterOfIdeleClassStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterOfIdeleClassStatement.lean#L7-L8

import Mathlib
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClassStatement
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hecke_character_of_idele_class : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ χ : Chr F E, IsHecke F E χ → ∃ H : Formalism.L2.Host.HChar E, (∀ (W : HeightOneSpectrum (𝓞 E)) (x : (W.adicCompletion E)ˣ), H.loc W x = locChar χ W x) ∧ ∀ (τ : ∀ w : InfinitePlace F, EmbOver E w) (m : InfinitePlace F → ℤ), HasExp τ χ m → H.HasInf (fun w => (τ w).1) m := by sorry
