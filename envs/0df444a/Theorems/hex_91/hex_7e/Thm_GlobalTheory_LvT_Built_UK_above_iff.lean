-- Prove2me | Theorems.hex_91.hex_7e.Thm_GlobalTheory_LvT_Built_UK_above_iff
-- name    : GlobalTheory.LvT.Built.UK.above_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:45:34.2835+00:00
-- url     : https://prove2.me/theorems/917e67a1-8b77-50a9-8f4e-4abdb09c01c6
-- title:
--   UK: above iff
-- statement:
--   The UK construction uses the above iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HeckeLawPointKernelOfCoefficientKernel.lean#L90-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HeckeLawPointKernelOfCoefficientKernel.lean#L90-L134

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}

theorem GlobalTheory.LvT.Built.UK.above_iff (sp : Split A T) (ht : A.Tied T) {b : S.β} (P : ST) {d d₁ : S.D b} (ho : (sp.off b).r d d₁) :
    Above A b P d d₁ ↔
      (∀ Q, Q ≠ P → pair ((tAt sp).unif Q) _ (ht.ok b d₁) = pair ((tAt sp).unif Q) _ (ht.ok b d)) ∧
      (pair ((tAt sp).unif P) _ (ht.ok b d)).Inc (pair ((tAt sp).unif P) _ (ht.ok b d₁)) := by sorry
