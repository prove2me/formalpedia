-- Prove2me | Theorems.hex_55.hex_a0.Thm_UpperTheory_V_GradeZeroInterpolatingElement_twoIrr
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.twoIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:07.783141+00:00
-- url     : https://prove2.me/theorems/55a0e768-2e88-52d5-b1d2-f0b5471adc5b
-- title:
--   Grade Zero Interpolating Element: two Irr
-- statement:
--   The Grade Zero Interpolating Element construction uses the two Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TwoIrr.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TwoIrr.lean#L42-L66

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TriComb
import Definitions.hex_76.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DiagCases
import Definitions.hex_99.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanZero
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_7d.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLimit
import Definitions.hex_92.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GeAlgTop
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_b7.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoIrr
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.twoIrr :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ [GradedAlgebra M.gr], Loc.LocalPublishedTheorems → SoV Ω l → D.Fin0 → D.NoEnd → ∀ ξ : M.SS →ₐ[c.O] PadicAlgCl l, TwoSigned M.gr (ξ.comp M.toSS) → Irr (M.rep ξ) := by sorry
