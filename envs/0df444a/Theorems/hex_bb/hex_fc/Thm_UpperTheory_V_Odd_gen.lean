-- Prove2me | Theorems.hex_bb.hex_fc.Thm_UpperTheory_V_Odd_gen
-- name    : UpperTheory.V.Odd.gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:16:58.137179+00:00
-- url     : https://prove2.me/theorems/bbfcaf5e-cdd9-54ea-adab-ef3647f851e4
-- title:
--   Odd: gen
-- statement:
--   The Odd construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/Imports.lean#L11-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/Imports.lean#L11-L46

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_3c.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_LenOfCard
import Definitions.hex_ec.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_UnrInj
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_UnrSel
import Definitions.hex_07.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_SelCard
import Definitions.hex_ef.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_FnOne
import Definitions.hex_e5.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LogH
import Definitions.hex_85.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_Imports
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.gen :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N → Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℤ), ∃ g : ℕ, Module.length ℤ_[l] (Submodule.torsionBy ℤ_[l] (H1 (qzTw D e)) (l : ℤ_[l])) ≤ g ∧ (g : ℝ) ≤ 8 * l * Module.finrank ℚ E * Real.log ((l : ℝ) * N) := by sorry
