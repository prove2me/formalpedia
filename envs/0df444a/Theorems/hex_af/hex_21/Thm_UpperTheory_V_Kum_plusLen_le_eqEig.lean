-- Prove2me | Theorems.hex_af.hex_21.Thm_UpperTheory_V_Kum_plusLen_le_eqEig
-- name    : UpperTheory.V.Kum.plusLen_le_eqEig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:39.214624+00:00
-- url     : https://prove2.me/theorems/af21ffc0-c890-5a88-a89f-bde2e006a500
-- title:
--   Kum: plus Len le eq Eig
-- statement:
--   The Kum construction uses the plus Len le eq Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/MinusLenLeOfCl.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/MinusLenLeOfCl.lean#L137-L139

import Definitions.hex_91.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenDirected
import Definitions.hex_e7.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CycZConjGal
import Definitions.hex_a8.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RestrMem
import Definitions.hex_84.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfMem
import Definitions.hex_7d.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfKer
import Definitions.hex_99.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfSign
import Definitions.hex_87.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfInj
import Definitions.hex_6f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullEq
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullMem
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_91.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_IsCMOfConj
import Definitions.hex_f7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_QzBasic
import Definitions.hex_a8.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_MinusLenLeOfCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Kum
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable [IsCMField F]

theorem UpperTheory.V.Kum.plusLen_le_eqEig (D : LData F Ω l) {e : ℕ} (he : e ≠ 0) {σ : Ω ≃+* Ω} (hσ : IsConjOm σ) :
    plusLen D e ≤ Module.length ℤ_[l] (EqEig l (Uinf F Ω l) (qzG F Ω l e) σ 1) + errTwo l := by sorry
