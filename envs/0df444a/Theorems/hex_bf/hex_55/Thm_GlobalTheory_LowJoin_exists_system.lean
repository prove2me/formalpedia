-- Prove2me | Theorems.hex_bf.hex_55.Thm_GlobalTheory_LowJoin_exists_system
-- name    : GlobalTheory.LowJoin.exists_system
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:42:29.285663+00:00
-- url     : https://prove2.me/theorems/bf55e57f-1a2d-57f5-901e-847361e8cc45
-- title:
--   Low Join: exists system
-- statement:
--   The Low Join construction uses the exists system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L90-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L90-L174

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeClasses
import Definitions.hex_b7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
import Definitions.hex_73.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRationStatement
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumnsStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueCompletionMatrixOfRationalTwistAutStatement
import Definitions.hex_6a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstStepCompletionRepresentativesEqOneStatement
import Definitions.hex_4b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativeMemPreviousIndexSetStatement
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSameDoubleCosetCompletionRowRepresentativesStatement
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativesNormalFormModUnipotentStatement
import Definitions.hex_e6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalDoubleCosetRepresentativeBoundsStatement
import Definitions.hex_7f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistIndexRepresentativeOfBoundsStatement
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousOfCond
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowJoin
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S₀ : Set ℕ} {mu : Tup X.F X.E X.K S₀}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {s : ℕ}

theorem GlobalTheory.LowJoin.exists_system {σ₀ : X.K →+* ℂ} {P : rowSG Pr sel mu} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {ι : X.E →+* k} {W : TwData k} [MeasurableSpace k] [BorelSpace k] {ν : Measure k}
    (hν : IsUnitVol ν) (hA : AtTwist (R := R) sel mu cst σ₀ P ι s W) (hL : L.Ok Ch sel mu cst G s) (hI : IdxProd sel mu cst L)
    (hM : s + 1 ≤ cst.M) :
    ∃ A, (W.T s R).IsRepSystem A W.ψ ν ∧ (W.T s R).Adapted A (box _ (W.ϖ ^ cst.M)⁻¹) (box _ (W.ϖ ^ cst.M)) ∧
      (∀ j c h, Nonempty (L.β j) → A j c h = {g | ∃ b : L.β j, IsGL ι (L.h j b P) g}) ∧
      ∀ j c (h : j + 1 + c = s), Nonempty (L.β j) → (A (j + 1) c h).Nonempty →
        ∃ γ : AutY X R (j + 1), Bdd Pr (j + 1) P.1 γ ∧ ∃ al : L.β j, FiniteSumNonzeroLargeDepth Ch sel mu cst j P (L.h j al P) γ := by sorry
