-- Prove2me | Theorems.hex_62.hex_22.Thm_GlobalTheory_CompanionTheory_DegBasisGen_ultra
-- name    : GlobalTheory.CompanionTheory.DegBasisGen.ultra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:41:16.446123+00:00
-- url     : https://prove2.me/theorems/6222c94d-9e87-42eb-a20a-673ee628211e
-- title:
--   Deg Basis Gen: ultra
-- statement:
--   The Deg Basis Gen construction uses the ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBasisGeneral.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBasisGeneral.lean#L13-L15

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBasisGen
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegBasisGen.ultra (w : HeightOneSpectrum (𝓞 E)) : IsUltrametricDist (w.adicCompletion E) := by sorry
