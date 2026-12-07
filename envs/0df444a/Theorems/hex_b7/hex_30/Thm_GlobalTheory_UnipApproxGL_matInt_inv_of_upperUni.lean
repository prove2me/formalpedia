-- Prove2me | Theorems.hex_b7.hex_30.Thm_GlobalTheory_UnipApproxGL_matInt_inv_of_upperUni
-- name    : GlobalTheory.UnipApproxGL.matInt_inv_of_upperUni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:54:58.91684+00:00
-- url     : https://prove2.me/theorems/b7309057-f8b3-5900-b534-983f10c89de7
-- title:
--   Unip Approx GL: mat Int inv of upper Uni
-- statement:
--   The Unip Approx GL construction uses the mat Int inv of upper Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StrongApproximationUpperUnitriangularFiniteAdele.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StrongApproximationUpperUnitriangularFiniteAdele.lean#L79-L92

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrongApproximationUpperUnitriangularFiniteAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnipApproxGL
open NumberField IsDedekindDomain Matrix PIW.ClassFinD
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.UnipApproxGL.matInt_inv_of_upperUni {n : ℕ} (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (hg : IsUpperUni g.val) (hi : MatInt g.val) : MatInt g⁻¹.val := by sorry
