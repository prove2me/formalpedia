-- Prove2me | Theorems.hex_87.hex_9e.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_det_mul_apply
-- name    : GlobalTheory.HilbertThetaSeries.SlashCocycle.det_mul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:20:08.148599+00:00
-- url     : https://prove2.me/theorems/879e1414-7377-54a0-97ae-0d744a3a876c
-- title:
--   Slash Cocycle: det mul apply
-- statement:
--   The Slash Cocycle construction uses the det mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashUnnormalizedConstMul.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashUnnormalizedConstMul.lean#L16-L19

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.SlashCocycle
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.SlashCocycle.det_mul_apply (v : InfinitePlace F) (h h' : GL (Fin 2) (InfinitePlace F → ℝ)) :
    ((h * h' : GL (Fin 2) (InfinitePlace F → ℝ)) : Matrix (Fin 2) (Fin 2) (InfinitePlace F → ℝ)).det v =
      (h : Matrix (Fin 2) (Fin 2) (InfinitePlace F → ℝ)).det v * (h' : Matrix (Fin 2) (Fin 2) (InfinitePlace F → ℝ)).det v := by sorry
