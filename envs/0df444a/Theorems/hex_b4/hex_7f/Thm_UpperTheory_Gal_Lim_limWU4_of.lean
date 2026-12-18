-- Prove2me | Theorems.hex_b4.hex_7f.Thm_UpperTheory_Gal_Lim_limWU4_of
-- name    : UpperTheory.Gal.Lim.limWU4_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:47.179489+00:00
-- url     : https://prove2.me/theorems/b47f075c-e18b-5a9b-9efe-7d245e7b1620
-- title:
--   Lim: lim WU4 of
-- statement:
--   The Lim construction uses the lim WU4 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/LimFinOddOf.lean#L16-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/LimFinOddOf.lean#L16-L195

import Definitions.hex_03.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_ExistsTraceLimit
import Definitions.hex_6d.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_SlopeTestRemainingChoices
import Definitions.hex_1a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LimWUOfSeeds
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicLevelAwayNonsplit
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsExist
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosedAtL
import Definitions.hex_8a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_LimFinOddOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Lim
open GlobalTheory.Cong.OffTLimit GlobalTheory.CongL.UnitLim

theorem UpperTheory.Gal.Lim.limWU4_of : ∀ (Rk : ℕ → Prop) (Ty : UnitaryAutomorphicTypeClass) (Gen : ℕ → ℕ → Multiset ℂˣ → Prop) (Wt : SeedWtU),
    SeedWU4 Rk Ty Gen Wt → CongUW4 Rk Ty Gen Wt → LimWU4 Rk := by sorry
