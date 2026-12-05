-- Prove2me | Theorems.hex_d8.hex_05.Thm_GlobalTheory_ThetaMove_CommonRef_mem_localization_of_inv_smul_mem
-- name    : GlobalTheory.ThetaMove.CommonRef.mem_localization_of_inv_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:45:47.44266+00:00
-- url     : https://prove2.me/theorems/d805b340-0839-5563-9c31-9693f4f6e92a
-- title:
--   Common Ref: mem localization of inv smul mem
-- statement:
--   The Common Ref construction uses the mem localization of inv smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsNatMulIntegral.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsNatMulIntegral.lean#L76-L80

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_0a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatSmulMemOfFg
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.CommonRef
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W] [Module E W] [IsScalarTower (𝓞 E) E W]

theorem GlobalTheory.ThetaMove.CommonRef.mem_localization_of_inv_smul_mem {M N : Submodule (𝓞 E) W} {m : ℕ} (hm : 0 < m) (h : ∀ x ∈ N, (m : 𝓞 E) • x ∈ M)
    (Q : HeightOneSpectrum (𝓞 E)) {x : W} (hx : (m : E)⁻¹ • x ∈ localization₂ Q.asIdeal N) : x ∈ localization₂ Q.asIdeal M := by sorry
