-- Prove2me | Theorems.hex_af.hex_30.Thm_GlobalTheory_HtOrth_Transp_vInf_mulVec_le
-- name    : GlobalTheory.HtOrth.Transp.vInf_mulVec_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:53.600068+00:00
-- url     : https://prove2.me/theorems/af30fa33-56f4-51c4-a7bd-684aa1844b2e
-- title:
--   Transp: v Inf mul Vec le
-- statement:
--   The Transp construction uses the v Inf mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicVectorSizeSeenOrthogonalSummandLe.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicVectorSizeSeenOrthogonalSummandLe.lean#L94-L104

import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtOrth GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}

theorem GlobalTheory.HtOrth.Transp.vInf_mulVec_le {m n : ℕ} (Y : Matrix (Fin m) (Fin n) (AE D)) (x : Fin n → AE D)
    (w : InfinitePlace D.host.F) : vInf w (Y *ᵥ x) ≤ bI Y w * vInf w x := by sorry
