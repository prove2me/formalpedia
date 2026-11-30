-- Prove2me | Theorems.hex_d5.hex_a1.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__V_inj_977c48097062
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__V_inj_977c48097062
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:29.93749+00:00
-- url     : https://prove2.me/theorems/d5a17b06-6cf3-4a6a-a41c-1dd5127275c7
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  V inj 977c48097062: P2 M Formalism Main Notions N Ln34 framepf  V inj 977c48097062
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  V inj 977c48097062 construction uses the P2 M Formalism Main Notions N Ln34 framepf  V inj 977c48097062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLoc.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLoc.lean#L43-L53

import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__V_inj_977c48097062 : Function.Injective (ιV PD (LL := LL) (V := T.V)) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_ιV_inj» := P2M_Formalism_MainNotions_N_Ln34_framepf__V_inj_977c48097062
