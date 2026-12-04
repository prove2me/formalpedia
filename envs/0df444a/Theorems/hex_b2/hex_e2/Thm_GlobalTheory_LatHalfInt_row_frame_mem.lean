-- Prove2me | Theorems.hex_b2.hex_e2.Thm_GlobalTheory_LatHalfInt_row_frame_mem
-- name    : GlobalTheory.LatHalfInt.row_frame_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:05.66681+00:00
-- url     : https://prove2.me/theorems/b2e283dc-d6d0-5782-a069-89e2a1e89f96
-- title:
--   Lat Half Int: row frame mem
-- statement:
--   The Lat Half Int construction uses the row frame mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameMatricesIntegralOfMemCompletedLattice.lean#L85-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameMatricesIntegralOfMemCompletedLattice.lean#L85-L126

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_78.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDenNotMemOfCountEqZero
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open Classical
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LatHalfInt
variable {D : D7}

theorem GlobalTheory.LatHalfInt.row_frame_mem {S : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} (hS : IsSelfDualC S Λ)
    {β : GL (Fin S.rank) (EAf D)} (hβ : IsFrame β Λ) {s : Fin S.rank → D.host.E} (hs : s ∈ Λ) (k : Fin S.rank) :
    ((fun j => eToEAf D (∑ i, star (s i) * S.gram i j)) ᵥ* β.val) k ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by sorry
