-- Prove2me | Theorems.hex_8e.hex_1e.Thm_GlobalTheory_ThKTorus_IntegralOfAdic_integral_of_evFin_mem
-- name    : GlobalTheory.ThKTorus.IntegralOfAdic.integral_of_evFin_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:52.57733+00:00
-- url     : https://prove2.me/theorems/8e1e9c23-deda-529e-9034-3e832d1407be
-- title:
--   Integral Of Adic: integral of ev Fin mem
-- statement:
--   The Integral Of Adic construction uses the integral of ev Fin mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledIntegralOfLocal.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledIntegralOfLocal.lean#L20-L41

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocal
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.IntegralOfAdic

theorem GlobalTheory.ThKTorus.IntegralOfAdic.integral_of_evFin_mem (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ}
    (blk : Fin q → Finset κ) (t : Fin q → ℝ) (m : ℕ) (ξ : κ → F) (j : κ)
    (h : ∀ v : Pl F, evFin F v ((m : AF F) * blkScale blk t (fun j => algebraMap F (AF F) (ξ j)) j) ∈ v.adicCompletionIntegers F) :
    IsIntegral ℤ ((m : F) * ξ j) := by sorry
