-- Prove2me | Theorems.hex_9a.hex_28.Thm_PositivityTheory_BCUSide_HermitianLocalForms_Lem_ratio_poly
-- name    : PositivityTheory.BCUSide.HermitianLocalForms.Lem.ratio_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:44:05.146796+00:00
-- url     : https://prove2.me/theorems/9a288f57-994a-587d-b0e7-edcdd75221f2
-- title:
--   Lem: ratio poly
-- statement:
--   The Lem construction uses the ratio poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L23-L23

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_49.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPolynomialInStatement
import Definitions.hex_2d.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassFirstStatement
import Definitions.hex_c8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassSecondStatement
import Definitions.hex_e7.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassThirdStatement
import Definitions.hex_78.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialChineseRemainderStatement
import Definitions.hex_5a.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvolutionCompatiblePolynomialStatement
import Definitions.hex_6d.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveHermitianPolynomialStatement
import Definitions.hex_fa.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMemNormGroupStatement
import Definitions.hex_f2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNonsplitSignPlacesStatement
import Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_FiniteRefSign
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
open PositivityTheory PositivityTheory.BCUSide PositivityTheory.BCUSide.HermitianLocalForms PositivityTheory.BCUSide.HermitianLocalForms.Lem

theorem PositivityTheory.BCUSide.HermitianLocalForms.Lem.ratio_poly : ∀ (K : Type) [Field K] (σ : K →+* K) (n : ℕ) (A H₀ H : Matrix (Fin n) (Fin n) K), IsUnit A.det → A.charpoly.Separable → H₀.det ≠ 0 → cT σ A * H₀ * A = H₀ → cT σ A * H * A = H → ∃ m : K[X], H = H₀ * aeval A m := by sorry
