-- Prove2me | Theorems.hex_87.hex_13.Thm_UpperTheory_V_GradeZeroInterpolatingElement_m1b
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.m1b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:28.196251+00:00
-- url     : https://prove2.me/theorems/87135866-97b6-50b6-8c7b-596675067be2
-- title:
--   Grade Zero Interpolating Element: m1b
-- statement:
--   The Grade Zero Interpolating Element construction uses the m1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/QuotientSaturatedSquareTorsionFree.lean#L229-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/QuotientSaturatedSquareTorsionFree.lean#L229-L253

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_00.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
import Definitions.hex_ae.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ASmooth
import Definitions.hex_f0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CotFg
import Definitions.hex_9e.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartRank
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Definitions.hex_ae.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerExtend
import Definitions.hex_0c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_SpansOfDer
import Definitions.hex_b6.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_QuotientSaturatedSquareTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.m1b :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ [GradedAlgebra M.gr], SoV Ω l → SpansCot M.x0 M.gr (-1) M.eqns.F ∧ SpansCot M.x0 M.gr (-2) M.eqns.G ∧ SpansCot M.x0 M.gr 0 M.eqns.Z := by sorry
