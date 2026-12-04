-- Prove2me | Theorems.hex_d8.hex_b1.Thm_GlobalTheory_T_negDefinite_selfDualStabilizer_volume_one
-- name    : GlobalTheory.T.negDefinite_selfDualStabilizer_volume_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:44:46.478856+00:00
-- url     : https://prove2.me/theorems/d8b1a326-04f5-5703-9e64-dbed50605b8b
-- title:
--   T: neg Definite self Dual Stabilizer volume one
-- statement:
--   The T construction uses the neg Definite self Dual Stabilizer volume one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegDefiniteSelfDualStabilizerVolumeOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NegDefiniteSelfDualStabilizerVolumeOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOne
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.negDefinite_selfDualStabilizer_volume_one : ∀ (D : D7) (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) → ∀ μ : Measure (HA (AF D.host.F) D.sp.cm.sig W.gram), IsVolMeas D W 0 n μ → μ (StabFin.SFin D.sp.cm.sig W.gram (L0c D W) : Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) = 1 := by sorry
