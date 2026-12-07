-- Prove2me | Theorems.hex_97.hex_59.Thm_PositivityTheory_BCUSide_HermitianLocalForms_Lem_exists_plus
-- name    : PositivityTheory.BCUSide.HermitianLocalForms.Lem.exists_plus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:44:03.080002+00:00
-- url     : https://prove2.me/theorems/97592165-26db-515c-b1eb-01711652932d
-- title:
--   Lem: exists plus
-- statement:
--   The Lem construction uses the exists plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L27-L27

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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

theorem PositivityTheory.BCUSide.HermitianLocalForms.Lem.exists_plus : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (hv : w.under (𝓞 (maximalRealSubfield E)) = v), ∀ (n : ℕ) (γ₀ : GL (Fin n) E), γ₀.val.charpoly ∈ Ell E n → ∀ H₀ : Matrix (Fin n) (Fin n) E, IsHerm (IsCMField.complexConj E).toRingEquiv.toRingHom H₀ → H₀.det ≠ 0 → cT (IsCMField.complexConj E).toRingEquiv.toRingHom γ₀.val * H₀ * γ₀.val = H₀ → ∀ m : (w.adicCompletion E)[X], IsHerm (cj w) ((H₀.map (algebraMap E (w.adicCompletion E))) * aeval (γ₀.val.map (algebraMap E (w.adicCompletion E))) m) → ((H₀.map (algebraMap E (w.adicCompletion E))) * aeval (γ₀.val.map (algebraMap E (w.adicCompletion E))) m).det ≠ 0 → ∀ (r : ℕ) (Q : SelfRecip E r), Q.1 ∣ γ₀.val.charpoly → ∃ x : ((v.adicCompletion (maximalRealSubfield E)) ⊗[(maximalRealSubfield E)] plus Q)ˣ, inclPlus Q (v.adicCompletion (maximalRealSubfield E)) (x : (v.adicCompletion (maximalRealSubfield E)) ⊗[(maximalRealSubfield E)] plus Q) = locPhi hU w hw v hv Q m := by sorry
