-- Prove2me | Theorems.hex_93.hex_3b.Thm_UpperTheory_V_Kum_resInfSign
-- name    : UpperTheory.V.Kum.resInfSign
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:46.77096+00:00
-- url     : https://prove2.me/theorems/933bf710-9a50-474f-9e90-2171311c22b9
-- title:
--   Kum: res Inf Sign
-- statement:
--   The Kum construction uses the res Inf Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/ResInfSign.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/ResInfSign.lean#L24-L32

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_84.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfMem
import Definitions.hex_20.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfConj
import Definitions.hex_99.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum

theorem UpperTheory.V.Kum.resInfSign :
    ∀ (F Ω : Type) [Field F] [NumberField F] [IsCMField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (D : LData F Ω l) (e : ℕ) (σ : Ω ≃+* Ω), IsConjOm σ →
    (ShaPlus D e).map (resInf D e) ≤ EqEig l (Uinf F Ω l) (qzG F Ω l e) σ 1 ∧ (ShaMinus D e).map (resInf D e) ≤ EqEig l (Uinf F Ω l) (qzG F Ω l e) σ (-1) := by sorry
