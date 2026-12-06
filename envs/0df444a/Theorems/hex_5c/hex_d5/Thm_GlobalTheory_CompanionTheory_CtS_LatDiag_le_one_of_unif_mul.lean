-- Prove2me | Theorems.hex_5c.hex_d5.Thm_GlobalTheory_CompanionTheory_CtS_LatDiag_le_one_of_unif_mul
-- name    : GlobalTheory.CompanionTheory.CtS.LatDiag.le_one_of_unif_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:19.286455+00:00
-- url     : https://prove2.me/theorems/5cd5f853-d292-575c-90e3-c9a5920ac50f
-- title:
--   Lat Diag: le one of unif mul
-- statement:
--   The Lat Diag construction uses the le one of unif mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalLatticeIndexPow.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalLatticeIndexPow.lean#L30-L43

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_9b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalLatticeIndexPow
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.LatDiag
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem GlobalTheory.CompanionTheory.CtS.LatDiag.le_one_of_unif_mul {ϖ x : w.adicCompletion E} (h : IsUnifV E w ϖ)
    (hx : Valued.v (ϖ * x) < 1) : Valued.v x ≤ 1 := by sorry
