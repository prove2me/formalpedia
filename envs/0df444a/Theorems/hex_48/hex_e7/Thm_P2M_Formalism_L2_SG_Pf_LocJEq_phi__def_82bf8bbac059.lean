-- Prove2me | Theorems.hex_48.hex_e7.Thm_P2M_Formalism_L2_SG_Pf_LocJEq_phi__def_82bf8bbac059
-- name    : P2M_Formalism_L2_SG_Pf_LocJEq_phi__def_82bf8bbac059
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:31.654262+00:00
-- url     : https://prove2.me/theorems/48e77fc5-187d-554c-aedd-6b6e1ab350c0
-- title:
--   P2 M Formalism L2 SG Pf Loc JEq phi  def 82bf8bbac059: P2 M Formalism L2 SG Pf Loc JEq phi  def 82bf8bbac059
-- statement:
--   The P2 M Formalism L2 SG Pf Loc JEq phi  def 82bf8bbac059 construction uses the P2 M Formalism L2 SG Pf Loc JEq phi  def 82bf8bbac059 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L109-L111

import Mathlib
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_69.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (hB : WuBessel C)

theorem P2M_Formalism_L2_SG_Pf_LocJEq_phi__def_82bf8bbac059 (u u' : D.what₂.Word) (τ : D.what₂.Tau) (m : MatKR D.R.k D.R.rS) :
    (locS hB u u' τ).Φ' m = sclOf hB u u' τ • bOf hB u' τ (X.B.σ (vOf X τ) (C.Q τ * m * C.Qi τ)
      (X.B.σ (vOf X τ) (C.Q τ * C.y τ * C.Qi τ) (X.B.w (vOf X τ)))) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocJEq».«phi'_def» := P2M_Formalism_L2_SG_Pf_LocJEq_phi__def_82bf8bbac059
