-- Prove2me | Theorems.hex_9d.hex_d3.Thm_Formalism_L2_SG_Pf_LocUnramB_local_unram
-- name    : Formalism.L2.SG.Pf.LocUnramB.local_unram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:30:35.092764+00:00
-- url     : https://prove2.me/theorems/9dd331f3-36d5-5425-a9bf-4301b8c5fc38
-- title:
--   Loc Unram B: local unram
-- statement:
--   The Loc Unram B construction uses the local unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L607-L747
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L607-L747

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem Formalism.L2.SG.Pf.LocUnramB.local_unram (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) (p : PlF D) (hA : ∀ p, Agree δ M p)
    (hg : Good δ M w p) (hψ : ∀ x ∈ (M p).R, (M p).psiR x = 1) (w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1))
    (hw₀ : modPt δ T T' p w = some w₀) (τ : Option ((M p).Cls D.R.rS)) (O : Set (LsDatumB.MatP D p)) :
    fL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) ∧
      gL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) := by sorry
