-- Prove2me | Theorems.hex_8c.hex_bc.Thm_GlobalTheory_OrbitIsoBasis_unitary_map
-- name    : GlobalTheory.OrbitIsoBasis.unitary_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:59:34.547603+00:00
-- url     : https://prove2.me/theorems/8cbc6f62-488b-5453-b1f2-1be6fb560629
-- title:
--   Orbit Iso Basis: unitary map
-- statement:
--   The Orbit Iso Basis construction uses the unitary map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L66-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_cc.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitNonsingular
import Theorems.hex_63.hex_51.Thm_GlobalTheory_FockCompare_RealAction_unitary_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5d.hex_16.Thm_GlobalTheory_Member_unitary_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.OrbitIsoBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.OrbitIsoBasis.unitary_map (σ : E →ₐ[F] E) {N : ℕ} (J M : Matrix (Fin N) (Fin N) E) :
    (M.map (inclR (F := F) (AF F)))ᵀ * incM F J * (M.map (inclR (F := F) (AF F))).map (cA σ) =
      (Mᵀ * J * M.map σ).map (inclR (F := F) (AF F)) := by sorry
