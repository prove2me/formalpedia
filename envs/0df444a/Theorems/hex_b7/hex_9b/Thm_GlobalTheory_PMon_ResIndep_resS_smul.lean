-- Prove2me | Theorems.hex_b7.hex_9b.Thm_GlobalTheory_PMon_ResIndep_resS_smul
-- name    : GlobalTheory.PMon.ResIndep.resS_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:23.563577+00:00
-- url     : https://prove2.me/theorems/b79bbf7d-21e1-5cd1-8da6-cdb70bdba9ed
-- title:
--   Res Indep: res S smul
-- statement:
--   The Res Indep construction uses the res S smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueIndepOfNotReducibleOverUnramified.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueIndepOfNotReducibleOverUnramified.lean#L35-L37

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReducibleOfStableRationalRowSubspaceStatement
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueIndepOfNotReducibleOverUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResIndep
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.ResIndep.resS_smul (m : ℕ) (u : n → P.R.BdR) (e : ↥(MaximalUnramifiedExtension l)) (d : n → ↥(MaximalUnramifiedExtension l)) :
    resS P m u (e • d) = kd P (fr l m e) * resS P m u d := by sorry
