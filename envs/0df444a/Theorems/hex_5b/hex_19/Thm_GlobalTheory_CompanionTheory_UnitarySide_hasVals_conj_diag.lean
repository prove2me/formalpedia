-- Prove2me | Theorems.hex_5b.hex_19.Thm_GlobalTheory_CompanionTheory_UnitarySide_hasVals_conj_diag
-- name    : GlobalTheory.CompanionTheory.UnitarySide.hasVals_conj_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:00.917267+00:00
-- url     : https://prove2.me/theorems/5b196f73-4070-5b50-9b04-bd80fb35d89b
-- title:
--   Unitary Side: has Vals conj diag
-- statement:
--   The Unitary Side construction uses the has Vals conj diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyConjDiagonal.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyConjDiagonal.lean#L26-L32

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_d0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_9a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyConjDiagonal
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitarySide
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.UnitarySide.hasVals_conj_diag (w : Pl E) (n : ℕ) (c : GLw n w) (u : Fin n → (w.adicCompletion E)ˣ)
    (a : Fin n → ℤ) (hu : ∀ i, ordL (u i : w.adicCompletion E) = a i) (g : GLw n w)
    (hg : g = c * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) u * c⁻¹) :
    HasVals g.val.charpoly a := by sorry
