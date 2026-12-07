-- Prove2me | Theorems.hex_5d.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_rel_2755032c602b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_rel_2755032c602b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:41.098684+00:00
-- url     : https://prove2.me/theorems/5d266037-6dc8-5660-97b2-9f6affd245e0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad rel 2755032c602b: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad rel 2755032c602b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad rel 2755032c602b construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad rel 2755032c602b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L189-L193

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_rel_2755032c602b {Z W : Matrix (Fin n) (Fin r) E} {c : Matrix (Fin r) (Fin r) E}
    (e : Formalism.UG.cT (σ : E →+* E) Z * J * W = c) :
    adMat F (Formalism.UG.cT (σ : E →+* E) Z * J) * adMat F W = c.map (inclR (F := F) (AF F)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«ad_rel» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_rel_2755032c602b
