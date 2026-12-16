-- Prove2me | Theorems.hex_5c.hex_c2.Thm_GlobalTheory_TruncFix_eval_mem_adm
-- name    : GlobalTheory.TruncFix.eval_mem_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:55:28.931494+00:00
-- url     : https://prove2.me/theorems/5cc26dc1-5cdf-5861-bef5-5849fef00c47
-- title:
--   Trunc Fix: eval mem adm
-- statement:
--   The Trunc Fix construction uses the eval mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenPlacesStable.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenPlacesStable.lean#L95-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_ad.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesInvariantStatement
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesSphericalStatement
import Definitions.hex_bc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedIdempotentTendstoStatement
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
import Definitions.hex_8f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerInertSphereStatement
import Definitions.hex_66.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStable
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
noncomputable section
open GlobalTheory GlobalTheory.TruncFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped Classical

theorem GlobalTheory.TruncFix.eval_mem_adm (κ : Type) [Fintype κ] (x : κ → AF F) :
    (LinearMap.proj x : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) ∈ (adeleClass F).adm κ := by sorry
