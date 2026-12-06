-- Prove2me | Theorems.hex_c3.hex_d6.Thm_GlobalTheory_CompanionTheory_CtS_Tr_diag_iff_latD
-- name    : GlobalTheory.CompanionTheory.CtS.Tr.diag_iff_latD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:41.165527+00:00
-- url     : https://prove2.me/theorems/c3d6ddc2-7d65-53cf-b11d-b1c5c177ca3f
-- title:
--   Tr: diag iff lat D
-- statement:
--   The Tr construction uses the diag iff lat D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIndexEqDiagonal.lean#L93-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIndexEqDiagonal.lean#L93-L139

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_9b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndexEqDiagonal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.Tr
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.CompanionTheory.CtS.Tr.diag_iff_latD {ϖ : w.adicCompletion E} (hϖ : IsUnifV E w ϖ) {a b : ℕ} (i j : ℕ)
    (W : Matrix (Fin a) (Fin b) (w.adicCompletion E)) :
    (IsInt w (diagJ a ϖ i * W) ∧ IsInt w (ϖ • (W * diagJ b ϖ⁻¹ j))) ↔ W ∈ latD ϖ a b i j := by sorry
