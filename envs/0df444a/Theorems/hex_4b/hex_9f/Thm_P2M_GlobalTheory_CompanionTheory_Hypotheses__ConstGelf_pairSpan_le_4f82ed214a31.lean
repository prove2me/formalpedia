-- Prove2me | Theorems.hex_4b.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_pairSpan_le_4f82ed214a31
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_pairSpan_le_4f82ed214a31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:26.169121+00:00
-- url     : https://prove2.me/theorems/4b9f2b8e-780d-5a85-a60a-0450b1baa952
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Gelf pair Span le 4f82ed214a31: P2 M Global Theory Companion Theory Hypotheses  Const Gelf pair Span le 4f82ed214a31
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Gelf pair Span le 4f82ed214a31 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Gelf pair Span le 4f82ed214a31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L23-L26

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_4d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowth
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstGelf
open MeasureTheory GlobalTheory.SiegelSet GlobalTheory.Mem.AutSpace GlobalTheory.SphSmooth
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_pairSpan_le_4f82ed214a31 (φ c : GA D V → ℂ) : pairSpan V φ c ≤ (derSpan V φ).prod (derSpan V c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstGelf».«pairSpan_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_pairSpan_le_4f82ed214a31
