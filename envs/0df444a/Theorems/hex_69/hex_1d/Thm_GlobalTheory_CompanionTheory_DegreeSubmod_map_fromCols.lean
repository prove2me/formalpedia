-- Prove2me | Theorems.hex_69.hex_1d.Thm_GlobalTheory_CompanionTheory_DegreeSubmod_map_fromCols
-- name    : GlobalTheory.CompanionTheory.DegreeSubmod.map_fromCols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:36:41.20349+00:00
-- url     : https://prove2.me/theorems/691d5970-e670-5d01-942c-b0affa6985bd
-- title:
--   Degree Submod: map from Cols
-- statement:
--   The Degree Submod construction uses the map from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeSubmoduleBound.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeSubmoduleBound.lean#L24-L26

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_6c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeSubmoduleBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegreeSubmod

theorem GlobalTheory.CompanionTheory.DegreeSubmod.map_fromCols {R S ι κ κ' : Type} (f : R → S) (P : Matrix ι κ R) (Q : Matrix ι κ' R) :
    (fromCols P Q).map f = fromCols (P.map f) (Q.map f) := by sorry
