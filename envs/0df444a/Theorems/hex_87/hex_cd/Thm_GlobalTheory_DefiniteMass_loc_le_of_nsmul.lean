-- Prove2me | Theorems.hex_87.hex_cd.Thm_GlobalTheory_DefiniteMass_loc_le_of_nsmul
-- name    : GlobalTheory.DefiniteMass.loc_le_of_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:16.838064+00:00
-- url     : https://prove2.me/theorems/87cdea02-da5f-5942-99d7-3b37ded3c756
-- title:
--   Definite Mass: loc le of nsmul
-- statement:
--   The Definite Mass construction uses the loc le of nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedOfIsCMUnram.lean#L111-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedOfIsCMUnram.lean#L111-L124

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_5d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHost
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped Matrix
open GlobalTheory GlobalTheory.DefiniteMass
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.DefiniteMass.loc_le_of_nsmul {V : Type} [AddCommGroup V] [Module (𝓞 E) V] {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 E)} (hP : P.IsMaximal) (hpP : (p : 𝓞 E) ∈ P) {L M : Submodule (𝓞 E) V}
    (h : ∀ x ∈ L, ∃ k : ℕ, ¬ p ∣ k ∧ k • x ∈ M) :
    Formalism.HermitianLatticesTheory.loc (K := E) P L ≤ Formalism.HermitianLatticesTheory.loc (K := E) P M := by sorry
