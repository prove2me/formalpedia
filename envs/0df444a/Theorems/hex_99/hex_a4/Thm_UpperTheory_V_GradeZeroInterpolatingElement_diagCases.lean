-- Prove2me | Theorems.hex_99.hex_a4.Thm_UpperTheory_V_GradeZeroInterpolatingElement_diagCases
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.diagCases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:03.899732+00:00
-- url     : https://prove2.me/theorems/99a40895-5202-5f86-9805-b551f1e13a87
-- title:
--   Grade Zero Interpolating Element: diag Cases
-- statement:
--   The Grade Zero Interpolating Element construction uses the diag Cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/DiagCases.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/DiagCases.lean#L8-L31

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_78.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DiagChar
import Definitions.hex_2d.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ContentBoundLevel
import Definitions.hex_76.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DiagCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.diagCases :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → SoV Ω l → ∀ r, D.EPt r → DiagType r → ((∀ s ∈ D.Ip l, r s 0 0 = ((D.th s : c.O) : PadicAlgCl l)) ∧ ∀ i j, (wt i j).2 < 0 → ¬ Ge r i j) ∨ ((∀ s ∈ D.Ip l, r s 0 0 = ((D.al s : c.O) : PadicAlgCl l)) ∧ ∀ i j, 0 < (wt i j).2 → ¬ Ge r i j) := by sorry
