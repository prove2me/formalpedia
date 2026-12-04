-- Prove2me | Theorems.hex_94.hex_2a.Thm_GlobalTheory_HatNF_RaiseAdj_van_mulZ
-- name    : GlobalTheory.HatNF.RaiseAdj.van_mulZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:18:10.365821+00:00
-- url     : https://prove2.me/theorems/942aadbd-50c7-5b45-9b85-53720b87ecf8
-- title:
--   Raise Adj: van mul Z
-- statement:
--   The Raise Adj construction uses the van mul Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialRaisingOperatorsPointwiseAdjointPair.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialRaisingOperatorsPointwiseAdjointPair.lean#L85-L91

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_c6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBounded
import Definitions.hex_df.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DoubleCosetOfZetaEq
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjRaisingProjEqSmul
import Definitions.hex_b0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VanishAbstract
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialRaisingOperatorsPointwiseAdjointPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RaiseAdj
open Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}

theorem GlobalTheory.HatNF.RaiseAdj.van_mulZ {W : Module.End ℂ (Q.RadSp k r z z' π π')} {φ : ℂ → ℝ} (hW : NF.IsMulZ W fun ζ => (φ ζ : ℂ))
    {S : Set ℂ} (hS : tsupport φ ⊆ S) {K : Set (Q.Mx k r)}
    (hK : ∀ g ∈ Q.Glev k r (Fin.last r), g ∉ K → Q.zetaL k r z z' (Fin.last r) g ∉ S) (c : Fin r → ℂ)
    (Φ : Q.RadSp k r z z' π π') : Van c K (W Φ) := by sorry
