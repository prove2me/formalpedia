-- Prove2me | Theorems.hex_71.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_mul_diag_zero_a82800fea8af
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_mul_diag_zero_a82800fea8af
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:32.889845+00:00
-- url     : https://prove2.me/theorems/71e875ae-cd54-5311-a802-2700b9f19ffa
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb mul diag zero a82800fea8af: P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb mul diag zero a82800fea8af
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb mul diag zero a82800fea8af construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb mul diag zero a82800fea8af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L115-L122

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_59.hex_b3.Thm_Formalism_L2_Fam_ThC_embU
import Theorems.hex_4b.hex_12.Thm_Formalism_L2_Fam_ThC_frame_rel
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
open Formalism.L2.Fam.ThC (colM colM_vec frameMat_eq frame_rel perp_rel prM coM embU)
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY ind)
open Formalism.UG (cT)
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} {m : ℕ} {X Y : Matrix (Fin V.rank) (Fin m) D.host.E}
  {T : Finset (Fin m)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_mul_diag_zero_a82800fea8af {b : Type} [Fintype b] {N : Matrix b (Fin m) D.host.E} {I : Set (Fin m)}
    (h : ∀ a, ∀ i ∈ I, N a i = 0) : N * diagonal (ind I : Fin m → D.host.E) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UEmb».«mul_diag_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_mul_diag_zero_a82800fea8af
