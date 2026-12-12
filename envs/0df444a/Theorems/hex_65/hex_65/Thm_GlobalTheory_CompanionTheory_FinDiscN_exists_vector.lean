-- Prove2me | Theorems.hex_65.hex_65.Thm_GlobalTheory_CompanionTheory_FinDiscN_exists_vector
-- name    : GlobalTheory.CompanionTheory.FinDiscN.exists_vector
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T06:22:04.257202+00:00
-- url     : https://prove2.me/theorems/6565f62f-55f5-5af1-a240-fdc32d453342
-- title:
--   Fin Disc N: exists vector
-- statement:
--   The Fin Disc N construction uses the exists vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiscreteSpectrum.lean#L148-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiscreteSpectrum.lean#L148-L227

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.FinDiscN.exists_vector {Kf : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin N) (w.adicCompletion E))}
    (hK : PositivityTheory.Rg.BcB.F.F5.IsLevel Kf) {W : Submodule ℂ (Kinf E N → ℂ)} {V : Submodule ℂ (Sm E N)}
    (hV : IsDiscrete V) {σ' : ∀ w : HeightOneSpectrum (𝓞 E), SmIrr (GL (Fin N) (w.adicCompletion E))}
    (hloc : ∀ w, IsLocCompGL V w (σ' w)) (hsph : ∀ w, GlobalTheory.LGrp.IsSpherical (σ' w).ρ (Kf w))
    (hty : PositivityTheory.Rg.BcB.F.F5.HasKType W V) :
    ∃ ψ ∈ V, ψ ≠ 0 ∧ TypeW W ψ ∧ ∀ k ∈ adLevel Kf, finRep E N k ψ = ψ := by sorry
