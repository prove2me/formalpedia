-- Prove2me | Theorems.hex_a6.hex_8d.Thm_UpperTheory_V_Lit_Dr_sand_val
-- name    : UpperTheory.V.Lit.Dr.sand_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:05.974222+00:00
-- url     : https://prove2.me/theorems/a68d28c7-f563-51e0-96bd-a7b5dd9eb0b0
-- title:
--   Dr: sand val
-- statement:
--   The Dr construction uses the sand val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L57-L58

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.Lit.Dr.sand_val (g : GL (Fin a) (Cinf E)) (p : HV E a) :
    Matrix.of (sand g p).1 = g.val * Matrix.of p.1 * star g.val := by sorry
