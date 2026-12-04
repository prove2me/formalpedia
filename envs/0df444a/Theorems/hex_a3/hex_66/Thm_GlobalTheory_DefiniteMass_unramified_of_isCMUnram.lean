-- Prove2me | Theorems.hex_a3.hex_66.Thm_GlobalTheory_DefiniteMass_unramified_of_isCMUnram
-- name    : GlobalTheory.DefiniteMass.unramified_of_isCMUnram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:45:34.158775+00:00
-- url     : https://prove2.me/theorems/a366516e-9ba7-5c1a-9bb5-0ec63d19c322
-- title:
--   Definite Mass: unramified of is CMUnram
-- statement:
--   The Definite Mass construction uses the unramified of is CMUnram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedOfIsCMUnram.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnramifiedOfIsCMUnram.lean#L36-L43

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_5d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHost
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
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

theorem GlobalTheory.DefiniteMass.unramified_of_isCMUnram (hc : Formalism.HermitianLatticesTheory.IsCMUnram E) :
    Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) := by sorry
