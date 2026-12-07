-- Prove2me | Theorems.hex_4f.hex_b9.Thm_UpperTheory_nonempty_local_frames_of_good_data
-- name    : UpperTheory.nonempty_local_frames_of_good_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:51.822556+00:00
-- url     : https://prove2.me/theorems/4fb9b493-a06c-524b-a6f8-cbf5ef6a551b
-- title:
--   Upper Theory: nonempty local frames of good data
-- statement:
--   The Upper Theory construction uses the nonempty local frames of good data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NonemptyLocalFramesOfGoodData.lean#L117-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NonemptyLocalFramesOfGoodData.lean#L117-L214

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_e1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_Descend
import Definitions.hex_28.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocCondQ
import Definitions.hex_b4.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedOrigin
import Definitions.hex_70.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyLocalFramesOfGoodData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.GradeZeroInterpolatingElement.SymplecticFrames

theorem UpperTheory.nonempty_local_frames_of_good_data :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → LemmaP → PhiCond D.Gam l → D.Nums → ∀ L : LocBase D, Nonempty (Fr D L) := by sorry
