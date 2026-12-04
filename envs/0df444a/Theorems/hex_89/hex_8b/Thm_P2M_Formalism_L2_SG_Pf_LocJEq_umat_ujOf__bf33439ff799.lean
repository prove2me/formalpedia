-- Prove2me | Theorems.hex_89.hex_8b.Thm_P2M_Formalism_L2_SG_Pf_LocJEq_umat_ujOf__bf33439ff799
-- name    : P2M_Formalism_L2_SG_Pf_LocJEq_umat_ujOf__bf33439ff799
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:35.91597+00:00
-- url     : https://prove2.me/theorems/898b0bcc-6a31-540d-9709-7c460fb4e7b3
-- title:
--   P2 M Formalism L2 SG Pf Loc JEq umat uj Of  bf33439ff799: P2 M Formalism L2 SG Pf Loc JEq umat uj Of  bf33439ff799
-- statement:
--   The P2 M Formalism L2 SG Pf Loc JEq umat uj Of  bf33439ff799 construction uses the P2 M Formalism L2 SG Pf Loc JEq umat uj Of  bf33439ff799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L180-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L180-L181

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

theorem P2M_Formalism_L2_SG_Pf_LocJEq_umat_ujOf__bf33439ff799 {n : ℕ} {ε : Fin n → Bool} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ UJset ε) :
    umat (ujOf' M hM) = M := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocJEq».«umat_ujOf'» := P2M_Formalism_L2_SG_Pf_LocJEq_umat_ujOf__bf33439ff799
