-- Prove2me | Theorems.hex_91.hex_ce.Thm_UpperTheory_V_GradeZeroInterpolatingElement_tanGlob
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.tanGlob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:55:04.710844+00:00
-- url     : https://prove2.me/theorems/91cef282-8057-53fa-83ae-8ac078be8839
-- title:
--   Grade Zero Interpolating Element: tan Glob
-- statement:
--   The Grade Zero Interpolating Element construction uses the tan Glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TanGlob.lean#L298-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TanGlob.lean#L298-L315

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpWApply
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_3a.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_Minkowski
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_00.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal

theorem UpperTheory.V.GradeZeroInterpolatingElement.tanGlob :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → SoV Ω l → ∀ r' : G ℚ Ω →* M4 (DualNumber c.O), D.PtIn _ r' → (∀ g i j, (r' g i j).fst = D.r0 g i j) → ∀ w, w = -wPs ∨ w = 0 → (∀ g i j, wt i j ≠ w → (r' g i j).snd = 0) → ∀ g i j, (r' g i j).snd = 0 := by sorry
