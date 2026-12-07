-- Prove2me | Theorems.hex_be.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_form_4ae2d3696d93
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_form_4ae2d3696d93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:52.780885+00:00
-- url     : https://prove2.me/theorems/bebdac71-9c2f-551f-918f-66804fbe65f7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block form 4ae2d3696d93: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block form 4ae2d3696d93
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block form 4ae2d3696d93 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block form 4ae2d3696d93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L22-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L22-L79

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx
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
variable {R : Type} [CommRing R] {n d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_form_4ae2d3696d93 {s : R →+* R} {g J : Matrix (Fin n) (Fin n) R} {Xb Yb : Matrix (Fin n) (Fin d) R}
    {LX LY : Matrix (Fin d) (Fin n) R} (hJ : IsUnit J.det)
    (hg : Formalism.UG.cT s g * J * g = J) (eX : Formalism.UG.cT s Xb * J = LX) (eY : Formalism.UG.cT s Yb * J = LY)
    (xx : LX * Xb = 0) (xy : LX * Yb = 1) (yx : LY * Xb = 1) (yy : LY * Yb = 0)
    (hP : Formalism.UG.cT s (Xb * LY + Yb * LX) * J = J * (Xb * LY + Yb * LX))
    (hQ : g * (1 - (Xb * LY + Yb * LX)) = 1 - (Xb * LY + Yb * LX))
    (h1 : LX * (g * Xb) = 0) (h2 : LY * (g * Yb) = 0) :
    g = 1 + Xb * (LY * (g * Xb) - 1) * LY + Yb * (LX * (g * Yb) - 1) * LX ∧
      Formalism.UG.cT s (LY * (g * Xb)) * (LX * (g * Yb)) = 1 ∧
      Formalism.UG.cT s (LX * (g * Yb)) * (LY * (g * Xb)) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«block_form» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_form_4ae2d3696d93
