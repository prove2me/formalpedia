-- Prove2me | Theorems.hex_9d.hex_a2.Thm_UpperTheory_V_GradeZeroInterpolatingElement_aSmooth
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.aSmooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:21:01.882272+00:00
-- url     : https://prove2.me/theorems/9da2f7b2-3f9d-5cc2-845c-fb1aa3e0dcda
-- title:
--   Grade Zero Interpolating Element: a Smooth
-- statement:
--   The Grade Zero Interpolating Element construction uses the a Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ASmooth.lean#L1126-L1139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ASmooth.lean#L1126-L1139

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_ae.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ASmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.aSmooth :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, SmoothPt M.gr M.x0 (mDims M.r 0 M.r' 0 M.m) := by sorry
