-- Prove2me | Theorems.hex_86.hex_91.Thm_UpperTheory_isTypeWeilDeligne_iff_monodromy_zero_charpoly
-- name    : UpperTheory.isTypeWeilDeligne_iff_monodromy_zero_charpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:03.325923+00:00
-- url     : https://prove2.me/theorems/86919acd-94bf-59e7-800a-f6ff566057a0
-- title:
--   Upper Theory: is Type Weil Deligne iff monodromy zero charpoly
-- statement:
--   The Upper Theory construction uses the is Type Weil Deligne iff monodromy zero charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsTypeWeilDeligneIffMonodromyZeroCharpoly.lean#L145-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsTypeWeilDeligneIffMonodromyZeroCharpoly.lean#L145-L174

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_4a.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsTypeWeilDeligneIffMonodromyZeroCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
open Formalism.MainNotions.N (IsSSRep IsInv)
open scoped Matrix

theorem UpperTheory.isTypeWeilDeligne_iff_monodromy_zero_charpoly :
    ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (n : ℕ) (w : Plc L) (A : ValuationSubring Ω) (h : IsPlaceOver A w) (χ : Fin n → Ine (F := L) A →* ℂˣ) (x : WD h), IsTypeWD h χ x ↔ x.mono0 ∧ ∀ s, x.charPol (ineIncl h s) = ∏ i, (X - C (χ i s : ℂ)) := by sorry
