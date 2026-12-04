-- Prove2me | Theorems.hex_69.hex_f7.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_DetH_trB_expand
-- name    : Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH.trB_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:48:21.189334+00:00
-- url     : https://prove2.me/theorems/69f76e17-274b-57f4-b079-72bc16697257
-- title:
--   Det H: tr B expand
-- statement:
--   The Det H construction uses the tr B expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TrDetPfH.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TrDetPfH.lean#L54-L62

import Mathlib
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Definitions.hex_2f.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TrDetPfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH
variable {D : D7}
variable (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.DetH.trB_expand {N : ℕ} (ℓ : Module.Basis (Fin N) ℤ (X.Lb.restrictScalars ℤ)) (x y : (VS D).V) (hy : y ∈ X.Lb) :
    Algebra.trace ℚ D.host.E ((VS D).hT x y) =
      ∑ i, ((ℓ.repr ⟨y, hy⟩ i : ℤ) : ℚ) * Algebra.trace ℚ D.host.E ((VS D).hT x (ℓ i : (VS D).V)) := by sorry
