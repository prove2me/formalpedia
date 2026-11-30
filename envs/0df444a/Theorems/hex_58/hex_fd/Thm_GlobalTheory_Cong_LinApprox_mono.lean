-- Prove2me | Theorems.hex_58.hex_fd.Thm_GlobalTheory_Cong_LinApprox_mono
-- name    : GlobalTheory.Cong.LinApprox.mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:21:42.101265+00:00
-- url     : https://prove2.me/theorems/58fd8b98-4df5-5052-9976-20932bbe2a43
-- title:
--   Lin Approx: mono
-- statement:
--   The Lin Approx construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L33-L36

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]

theorem GlobalTheory.Cong.LinApprox.mono {Γ : Type} [Group Γ] {a : ℕ} {r : Γ →* GL (Fin a) k} {C D : Set (Γ →* GL (Fin a) k)}
    (h : LinApprox r C) (hCD : C ⊆ D) : LinApprox r D := by sorry
