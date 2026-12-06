-- Prove2me | Theorems.hex_5f.hex_f6.Thm_GlobalTheory_Cartier_SecAdd_sections_add_of_loc
-- name    : GlobalTheory.Cartier.SecAdd.sections_add_of_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:13:19.754927+00:00
-- url     : https://prove2.me/theorems/5ff65ba7-48af-58ee-930c-7fcef0414b30
-- title:
--   Sec Add: sections add of loc
-- statement:
--   The Sec Add construction uses the sections add of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsAddDivisor.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsAddDivisor.lean#L17-L52

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecAdd
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.Cartier.SecAdd.sections_add_of_loc [IsAffine X]
    (hloc : ∀ (D : CartierDiv X) (x : X) (g : X.functionFieldˣ), D.IsEqn x g →
      ∀ f : X.functionField, RegAt x (f * g) →
        ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧ s • f ∈ D.sections)
    (D E : CartierDiv X) : (D + E).sections = D.sections * E.sections := by sorry
