-- Prove2me | Theorems.hex_c2.hex_fb.Thm_GlobalTheory_LatAtHLat_mem_latAt_iff_hat
-- name    : GlobalTheory.LatAtHLat.mem_latAt_iff_hat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:13.671503+00:00
-- url     : https://prove2.me/theorems/c2fbaefd-ec37-54c4-b105-9cf70f528f4f
-- title:
--   Lat At HLat: mem lat At iff hat
-- statement:
--   The Lat At HLat construction uses the mem lat At iff hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLatAtIffHat.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLatAtIffHat.lean#L12-L29

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatAtHLat

theorem GlobalTheory.LatAtHLat.mem_latAt_iff_hat {D : D7} {S T : HSp D} (B : Base S T) (h : Bridge.Gf S) (x : Fin S.rank → D.host.E) :
    x ∈ B.latAt h ↔ (h.1⁻¹).1 *ᵥ (fun i => (1 : Af D.host.F) ⊗ₜ[D.host.F] x i) ∈
      GlobalTheory.AdLat.hat D.host.F (B.F.ΛS : Set (Fin S.rank → D.host.E)) := by sorry
