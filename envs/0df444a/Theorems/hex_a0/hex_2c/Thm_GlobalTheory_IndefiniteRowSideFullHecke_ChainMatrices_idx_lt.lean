-- Prove2me | Theorems.hex_a0.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ChainMatrices_idx_lt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.idx_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:20:07.698541+00:00
-- url     : https://prove2.me/theorems/a02cac3d-c121-51c9-a6a3-4fc4925a1019
-- title:
--   Chain Matrices: idx lt
-- statement:
--   The Chain Matrices construction uses the idx lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ChainMatrices.lean#L126-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ChainMatrices.lean#L126-L136

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.idx_lt {j : ℕ} (hj : j < D.R.m) (a : Fin (D.sp.Y j).rank) :
    ((a : ℕ) < D.R.k → (a : ℕ) < (D.sp.X j).rank) ∧
      (¬ (a : ℕ) < D.R.k + nAux D j → (a : ℕ) - nAux D j < (D.sp.X j).rank) := by sorry
