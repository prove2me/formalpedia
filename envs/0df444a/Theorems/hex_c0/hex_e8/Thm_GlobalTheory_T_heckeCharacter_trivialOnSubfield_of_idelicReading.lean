-- Prove2me | Theorems.hex_c0.hex_e8.Thm_GlobalTheory_T_heckeCharacter_trivialOnSubfield_of_idelicReading
-- name    : GlobalTheory.T.heckeCharacter_trivialOnSubfield_of_idelicReading
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:18:38.902559+00:00
-- url     : https://prove2.me/theorems/c0e8eb4b-2002-53af-89b2-b3bf1f7bc10d
-- title:
--   T: hecke Character trivial On Subfield of idelic Reading
-- statement:
--   The T construction uses the hecke Character trivial On Subfield of idelic Reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharacterTrivialOnSubfieldOfIdelicReadingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharacterTrivialOnSubfieldOfIdelicReadingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_09.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharacterTrivialOnSubfieldOfIdelicReading
import Mathlib
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharacterTrivialOnSubfieldOfIdelicReadingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Links NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeCharacter_trivialOnSubfield_of_idelicReading : ∀ (D : D7) (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E), ChrEq c χ → (∀ a : (AF D.host.F)ˣ, c (idF D a) = 1) → χ.TrivOn D.host.F := by sorry
