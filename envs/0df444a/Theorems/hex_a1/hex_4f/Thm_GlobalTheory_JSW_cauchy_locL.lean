-- Prove2me | Theorems.hex_a1.hex_4f.Thm_GlobalTheory_JSW_cauchy_locL
-- name    : GlobalTheory.JSW.cauchy_locL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:03.639223+00:00
-- url     : https://prove2.me/theorems/a14fea10-e1cc-5a65-b9ab-6ed971a4cecd
-- title:
--   JSW: cauchy loc L
-- statement:
--   The JSW construction uses the cauchy loc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MultisetProdMapProductEqProdProd.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MultisetProdMapProductEqProdProd.lean#L55-L62

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_d4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegreeStatement
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSubStatement
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOneStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegreeStatement
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW
open Finset

theorem GlobalTheory.JSW.cauchy_locL {m n : ℕ} (hmn : m ≤ n) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (q : ℕ) (s : ℂ)
    (hs : Summable fun l : {l : Fin m → ℕ // Antitone l} =>
      ‖schurAt (padTo hmn l.1) (fun i => (α i : ℂ)) * schurAt l.1 (fun j => (β j : ℂ))‖ *
        ‖(q : ℂ) ^ (-s)‖ ^ (∑ i, l.1 i)) :
    HasSum (fun l : {l : Fin m → ℕ // Antitone l} => schurAt (padTo hmn l.1) (fun i => (α i : ℂ)) *
      schurAt l.1 (fun j => (β j : ℂ)) * ((q : ℂ) ^ (-s)) ^ (∑ i, l.1 i))
      (locL q (Finset.univ.val.map α) (Finset.univ.val.map β) s) := by sorry
