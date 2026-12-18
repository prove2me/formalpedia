-- Prove2me | Theorems.hex_62.hex_04.Thm_GlobalTheory_ThetaFacMain_mem_polData_left
-- name    : GlobalTheory.ThetaFacMain.mem_polData_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T05:35:40.891743+00:00
-- url     : https://prove2.me/theorems/6204c849-af6f-53a6-9d15-dc3c3331f560
-- title:
--   Theta Fac Main: mem pol Data left
-- statement:
--   The Theta Fac Main construction uses the mem pol Data left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorization.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFactorization.lean#L19-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedRestrictionStatement
import Definitions.hex_35.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedIntegralStatement
import Definitions.hex_3e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedConstantStatement
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedEigenStatement
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacMain
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.ThetaFacMain.mem_polData_left {Φ Φ'} (h : PolMatch B G X R Rf Φ Φ') : Φ ∈ PolData B G.M := by sorry
