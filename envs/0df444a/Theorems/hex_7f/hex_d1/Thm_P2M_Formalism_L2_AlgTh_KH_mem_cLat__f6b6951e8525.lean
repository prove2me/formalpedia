-- Prove2me | Theorems.hex_7f.hex_d1.Thm_P2M_Formalism_L2_AlgTh_KH_mem_cLat__f6b6951e8525
-- name    : P2M_Formalism_L2_AlgTh_KH_mem_cLat__f6b6951e8525
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:20.548219+00:00
-- url     : https://prove2.me/theorems/7fd195a6-c63a-534d-9247-d56c562d7ece
-- title:
--   P2 M Formalism L2 Alg Th KH mem c Lat  f6b6951e8525: P2 M Formalism L2 Alg Th KH mem c Lat  f6b6951e8525
-- statement:
--   The P2 M Formalism L2 Alg Th KH mem c Lat  f6b6951e8525 construction uses the P2 M Formalism L2 Alg Th KH mem c Lat  f6b6951e8525 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerHalf.lean#L359-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerHalf.lean#L359-L363

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerHalf
import Theorems.hex_36.hex_0b.Thm_Formalism_L2_Ker_embH_inj
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_e4.hex_a9.Thm_Formalism_L2_Ker_expS_eq_one
import Theorems.hex_27.hex_2c.Thm_Formalism_L2_Ker_homAt_le_locP_perO
import Theorems.hex_04.hex_22.Thm_Formalism_L2_Ker_lf_mulLat
import Theorems.hex_2f.hex_5a.Thm_Formalism_L2_Ker_mem_of_forall_locP
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_67.hex_9d.Thm_Formalism_L2_Ker_ti_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps)
open Formalism.L2.Col (Fields Sp HomE homAt divLat mulLat IsSdLat conjPrime₂ cO algebraMap_cO mem_conjP)
open Formalism.L2.Ker (Amb VCx LamC BC embH perO halfAO halfBO twist₂ expS mem_twO nat_smul_mem mem_of_forall_locP
  expS_cases expS_eq_one embH_inj homAt_le_locP_perO lf_mulLat ti_exists_lift)
open Formalism.HermitianLatticesTheory (localization₂)
open Formalism.L2.AlgTh.KH

theorem P2M_Formalism_L2_AlgTh_KH_mem_cLat__f6b6951e8525 {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (Λ : AddSubgroup V) (y : V) :
    y ∈ cLat c Λ ↔ ∃ x ∈ Λ, c • x = y := by sorry

alias «Formalism».«L2».«AlgTh».«KH».«mem_cLat'» := P2M_Formalism_L2_AlgTh_KH_mem_cLat__f6b6951e8525
