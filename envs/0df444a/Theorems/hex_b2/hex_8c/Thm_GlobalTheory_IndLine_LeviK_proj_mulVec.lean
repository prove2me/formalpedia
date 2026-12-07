-- Prove2me | Theorems.hex_b2.hex_8c.Thm_GlobalTheory_IndLine_LeviK_proj_mulVec
-- name    : GlobalTheory.IndLine.LeviK.proj_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:58.636488+00:00
-- url     : https://prove2.me/theorems/b28c861c-e6d7-59e2-938f-fd2ae2e205b1
-- title:
--   Levi K: proj mul Vec
-- statement:
--   The Levi K construction uses the proj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean#L112-L125

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LeviK
variable {K : Type} [Field K] (c : K →+* K) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) K) (J₁ : Matrix (Fin d₁) (Fin d₁) K)
  (ι : Matrix (Fin d) (Fin d₁) K)
variable {c J J₁ ι}

theorem GlobalTheory.IndLine.LeviK.proj_mulVec (hc : ∀ a, c (c a) = a) (hJ : ∀ i j, c (J j i) = -J i j) (x : Fin d → K)
    (hx : ∀ u, ((ι *ᵥ u) ⬝ᵥ J *ᵥ fun i => c (x i)) = 0) : proj c J J₁ ι *ᵥ x = 0 := by sorry
