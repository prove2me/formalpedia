-- Prove2me | Theorems.hex_72.hex_ef.Thm_GlobalTheory_T_covolume_realSpecialUnitary_eq_flagDomain_mass
-- name    : GlobalTheory.T.covolume_realSpecialUnitary_eq_flagDomain_mass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:37:06.835704+00:00
-- url     : https://prove2.me/theorems/72ef4136-fe85-5dff-a0cf-cd23d8e80542
-- title:
--   T: covolume real Special Unitary eq flag Domain mass
-- statement:
--   The T construction uses the covolume real Special Unitary eq flag Domain mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeRealSpecialUnitaryEqFlagDomainMassStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeRealSpecialUnitaryEqFlagDomainMassStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMass
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMassStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covolume_realSpecialUnitary_eq_flagDomain_mass : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r) (FF : Set (ReciprocityTheory.L2DbarEstimates.V (nd X))) [MeasurableSpace (realSU X.Ψ X.Gm)] [BorelSpace (realSU X.Ψ X.Gm)], 1 ≤ r → (∀ γ ∈ X.Γ, (γ : Matrix (Fin r) (Fin r) E).det = 1) → IsOrth X x → IsFundSet X x FF → ENNReal.ofReal (((2 : ℝ) ^ (r * (r - 1) / 2) * (2 * Real.pi) ^ (r - 1) * Real.sqrt r) ^ fdeg E) * muF X x FF = covolume (inReal X.Ψ X.Gm X.Γ) (realSU X.Ψ X.Gm) (riemHaar X.Ψ X.Gm x) := by sorry
