-- Prove2me | Theorems.hex_b1.hex_e5.Thm_GlobalTheory_Mem_Col2_FullDt_isOpen_ker_u1Dt
-- name    : GlobalTheory.Mem.Col2.FullDt.isOpen_ker_u1Dt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:43:52.068733+00:00
-- url     : https://prove2.me/theorems/b1e5e6c7-38d1-52e5-97bd-243ab6b89f63
-- title:
--   Full Dt: is Open ker u1 Dt
-- statement:
--   The Full Dt construction uses the is Open ker u1 Dt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenKerNormOneFiniteAdeleDetClass.lean#L59-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenKerNormOneFiniteAdeleDetClass.lean#L59-L83

import Mathlib
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_de.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerNormOneFiniteAdeleDetClass
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt
attribute [local instance] rlt_top rlt_topRing adeles_t2Space
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {SG SQ : Finset (HeightOneSpectrum (𝓞 H.E))}

theorem GlobalTheory.Mem.Col2.FullDt.isOpen_ker_u1Dt : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SG SQ : Finset (HeightOneSpectrum (𝓞 H.E))), LevOk H SG SQ → letI := Formalism.BasicNotions.tensTopL (F := H.F) (E := H.E) (Formalism.L2.Herm.Af H.F); IsOpen {x : Formalism.L2.Herm.unitaryOneFiniteAdeles (host_cmData R H) | u1Dt H SQ x = 1} := by sorry
