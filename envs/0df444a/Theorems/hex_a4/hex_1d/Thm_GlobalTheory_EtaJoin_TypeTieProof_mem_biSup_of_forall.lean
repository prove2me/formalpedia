-- Prove2me | Theorems.hex_a4.hex_1d.Thm_GlobalTheory_EtaJoin_TypeTieProof_mem_biSup_of_forall
-- name    : GlobalTheory.EtaJoin.TypeTieProof.mem_biSup_of_forall
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:36:59.98057+00:00
-- url     : https://prove2.me/theorems/a41d7944-2097-57a1-8eff-6da707a11ddb
-- title:
--   Type Tie Proof: mem bi Sup of forall
-- statement:
--   The Type Tie Proof construction uses the mem bi Sup of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeSpaceProjectionToPointEigenspaces.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeSpaceProjectionToPointEigenspaces.lean#L25-L45

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.TypeTieProof

theorem GlobalTheory.EtaJoin.TypeTieProof.mem_biSup_of_forall {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] (H : ι → Submodule K V)
    (hind : iSupIndep H) (htop : ⨆ x, H x = ⊤) (Y : Set ι) (v : V)
    (h : ∀ x0, x0 ∉ Y → v ∈ ⨆ (x) (_ : x ≠ x0), H x) : v ∈ ⨆ x ∈ Y, H x := by sorry
